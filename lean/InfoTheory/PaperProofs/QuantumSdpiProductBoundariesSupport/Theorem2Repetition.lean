import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Lemma2States

/-!
# Universal Noncommutative Repetition Lower Bound (Theorem 2(1))

This module proves **Theorem 2(1)** of the manuscript:
1. Inverse bijection `curvatureFInv : ℝ → ℝ` of `curvatureF` on `[0, 1]`
   (`curvatureF_curvatureFInv`, `curvatureFInv_curvatureF`, `curvatureFInv_strictMonoOn`,
   `curvatureFInv_continuousOn`).
2. Tensor-power site operators `siteOp n k X` and exact trace factorization identities
   (`trace_kronPower_siteOp`, `trace_kronPower_siteOp_mul_self`, `trace_kronPower_siteOp_mul_ne`).
3. Non-Hermitian `M_u` operator inequality `0 ≤ g(u) ≤ 1` and `f_n(g(u)) ≤ g_n(u)` for all
   `u ∈ [0, 1]` and `n ≥ 1` (`binaryMixG_le_one`, `binaryMixG_kronPower_ge`).
4. Single-crossing integral comparison `F(f_n(F⁻¹(a(q)))) ≤ a_n(q)` (`binaryMixLocalBkm_kronPower_ge`)
   and commuting-output strengthening `f_n(a(q)) ≤ a_n(q)` (`binaryMixLocalBkm_kronPower_comm_ge`).
5. **Theorem 2(1)** (`theorem2_universal_repetition_lb`, `theorem2_strict_growth`,
   `theorem2_tendsto_one`, `theorem2_commuting_output_lb`):
   `η_D(N^{⊗ n}) ≥ c(N^{⊗ n}) ≥ F(f_n(F⁻¹(c(N))))` for every finite-dimensional quantum channel
   `N` with `d₁ ≥ 2` and every `n ≥ 1`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Inverse `F⁻¹` of `curvatureF` on `[0, 1]` -/

lemma curvatureF_surjOn_Icc : Set.SurjOn curvatureF (Icc 0 1) (Icc 0 1) := by
  intro y hy
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) curvatureF_continuousOn
  rw [curvatureF_zero, curvatureF_one] at hivt
  exact hivt hy

/-- Inverse bijection `F⁻¹ : [0, 1] → [0, 1]` of `curvatureF`. -/
def curvatureFInv (y : ℝ) : ℝ :=
  if hy : y ∈ Icc (0 : ℝ) 1 then Classical.choose (curvatureF_surjOn_Icc hy) else 0

lemma curvatureFInv_mem {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : curvatureFInv y ∈ Icc (0 : ℝ) 1 := by
  unfold curvatureFInv
  rw [dif_pos hy]
  exact (Classical.choose_spec (curvatureF_surjOn_Icc hy)).1

lemma curvatureF_curvatureFInv {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    curvatureF (curvatureFInv y) = y := by
  unfold curvatureFInv
  rw [dif_pos hy]
  exact (Classical.choose_spec (curvatureF_surjOn_Icc hy)).2

lemma curvatureFInv_curvatureF {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curvatureFInv (curvatureF s) = s := by
  have hFs : curvatureF s ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rw [← curvatureF_zero]; exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
    · rw [← curvatureF_one]; exact curvatureF_strictMonoOn.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
  exact curvatureF_strictMonoOn.injOn (curvatureFInv_mem hFs) hs (curvatureF_curvatureFInv hFs)

lemma curvatureFInv_zero : curvatureFInv 0 = 0 := by
  conv_lhs => rw [← curvatureF_zero]
  exact curvatureFInv_curvatureF ⟨le_rfl, zero_le_one⟩

lemma curvatureFInv_one : curvatureFInv 1 = 1 := by
  conv_lhs => rw [← curvatureF_one]
  exact curvatureFInv_curvatureF ⟨zero_le_one, le_rfl⟩

lemma curvatureFInv_strictMonoOn : StrictMonoOn curvatureFInv (Icc 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  have hle : curvatureFInv y₂ ≤ curvatureFInv y₁ := not_lt.mp hge
  have hFle := curvatureF_strictMonoOn.monotoneOn (curvatureFInv_mem hy₂) (curvatureFInv_mem hy₁) hle
  rw [curvatureF_curvatureFInv hy₁, curvatureF_curvatureFInv hy₂] at hFle
  linarith

lemma curvatureFInv_continuousOn : ContinuousOn curvatureFInv (Icc 0 1) := by
  intro y hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let s := curvatureFInv y
  have hs : s ∈ Icc (0 : ℝ) 1 := curvatureFInv_mem hy
  -- Bound from below and above using strict monotonicity of `F`.
  let s_lo := max 0 (s - ε / 2)
  let s_hi := min 1 (s + ε / 2)
  have hs_lo_mem : s_lo ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [hs.2])⟩
  have hs_hi_mem : s_hi ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [hs.1]), min_le_left _ _⟩
  have hδ_lo : 0 < if s = 0 then 1 else y - curvatureF s_lo := by
    split_ifs with h0
    · exact one_pos
    · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm h0)
      have hlt : s_lo < s := max_lt hs_pos (by linarith)
      have hFlt := curvatureF_strictMonoOn hs_lo_mem hs hlt
      rw [curvatureF_curvatureFInv hy] at hFlt; linarith
  have hδ_hi : 0 < if s = 1 then 1 else curvatureF s_hi - y := by
    split_ifs with h1
    · exact one_pos
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 h1
      have hlt : s < s_hi := lt_min hs_lt1 (by linarith)
      have hFlt := curvatureF_strictMonoOn hs hs_hi_mem hlt
      rw [curvatureF_curvatureFInv hy] at hFlt; linarith
  refine ⟨min (if s = 0 then 1 else y - curvatureF s_lo) (if s = 1 then 1 else curvatureF s_hi - y),
    lt_min hδ_lo hδ_hi, fun y' hy' hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlo : s - ε < curvatureFInv y' := by
    by_cases h0 : s = 0
    · linarith [(curvatureFInv_mem hy').1]
    · have hlt : curvatureF s_lo < y' := by
        have h1' := (abs_lt.mp hdist).1
        have hmin := min_le_left (if s = 0 then 1 else y - curvatureF s_lo) (if s = 1 then 1 else curvatureF s_hi - y)
        simp only [h0, ↓reduceIte] at h1' hmin
        linarith
      have hF := curvatureFInv_strictMonoOn
        ⟨by rw [← curvatureF_zero]; exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ hs_lo_mem hs_lo_mem.1,
         by rw [← curvatureF_one]; exact curvatureF_strictMonoOn.monotoneOn hs_lo_mem ⟨zero_le_one, le_rfl⟩ hs_lo_mem.2⟩
        hy' hlt
      rw [curvatureFInv_curvatureF hs_lo_mem] at hF
      linarith [le_max_right (0 : ℝ) (s - ε / 2)]
  have hhi : curvatureFInv y' < s + ε := by
    by_cases h1 : s = 1
    · linarith [(curvatureFInv_mem hy').2]
    · have hlt : y' < curvatureF s_hi := by
        have h2' := (abs_lt.mp hdist).2
        have hmin := min_le_right (if s = 0 then 1 else y - curvatureF s_lo) (if s = 1 then 1 else curvatureF s_hi - y)
        simp only [h1, ↓reduceIte] at h2' hmin
        linarith
      have hF := curvatureFInv_strictMonoOn hy'
        ⟨by rw [← curvatureF_zero]; exact curvatureF_strictMonoOn.monotoneOn ⟨le_rfl, zero_le_one⟩ hs_hi_mem hs_hi_mem.1,
         by rw [← curvatureF_one]; exact curvatureF_strictMonoOn.monotoneOn hs_hi_mem ⟨zero_le_one, le_rfl⟩ hs_hi_mem.2⟩
        hlt
      rw [curvatureFInv_curvatureF hs_hi_mem] at hF
      linarith [min_le_right (1 : ℝ) (s + ε / 2)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Tensor-Power Density Matrices and Site Operators `X_k` -/

/-- `n`-fold Kronecker product of a density matrix `A : DensityMatrix d`. -/
def matKronPowerDensity {d : ℕ} (A : DensityMatrix d) : (n : ℕ) → DensityMatrix (d ^ n)
  | 0 =>
    { mat := 1
      posSemidef := Matrix.PosSemidef.one
      trace_one := by rw [Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one] }
  | n + 1 =>
    { mat := kronMat (matKronPowerDensity A n).mat A.mat
      posSemidef := by
        have hAn := (matKronPowerDensity A n).posSemidef
        have hA := A.posSemidef
        let UAn := hermEigUnitary hAn.isHermitian
        let UA := hermEigUnitary hA.isHermitian
        have hsp : kronMat (matKronPowerDensity A n).mat A.mat =
            (kronMat UAn UA) * Matrix.diagonal (fun idx =>
              ((hAn.isHermitian.eigenvalues (finProdFinEquiv.symm idx).1 *
                hA.isHermitian.eigenvalues (finProdFinEquiv.symm idx).2 : ℝ) : ℂ)) *
            (kronMat UAn UA)ᴴ := by
          conv_lhs => rw [hermEig_spectral hAn.isHermitian, hermEig_spectral hA.isHermitian]
          rw [← kronMat_mul, ← kronMat_mul, ← kronMat_conjTranspose]
          congr 2
          ext r s
          obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
          obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
          rw [kronMat_finProdFinEquiv, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
          by_cases h : finProdFinEquiv (r₁, r₂) = finProdFinEquiv (s₁, s₂)
          · have hpair := finProdFinEquiv.injective h
            cases Prod.mk.inj hpair |>.1
            cases Prod.mk.inj hpair |>.2
            simp [Complex.ofReal_mul]
          · simp only [h, ↓reduceIte]
            by_cases h1 : r₁ = s₁
            · subst h1
              have h2 : r₂ ≠ s₂ := fun h2 => h (by rw [h2])
              simp [h2]
            · simp [h1]
        rw [hsp]
        exact (Matrix.PosSemidef.diagonal fun idx => Complex.zero_le_real.mpr
          (mul_nonneg (hAn.eigenvalues_nonneg _) (hA.eigenvalues_nonneg _))).mul_mul_conjTranspose_same
          (kronMat UAn UA)
      trace_one := by
        change (kronMat (matKronPowerDensity A n).mat A.mat).trace = 1
        rw [kronMat_trace, (matKronPowerDensity A n).trace_one, A.trace_one, mul_one] }

lemma matKronPowerDensity_mat {d : ℕ} (A : DensityMatrix d) (n : ℕ) :
    (matKronPowerDensity A n).mat = matKronPower A.mat n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change kronMat (matKronPowerDensity A k).mat A.mat = kronMat (matKronPower A.mat k) A.mat
    rw [ih]

/-- Operator `X_k` acting as `X` on site `k : Fin n` and `1_d` on all other sites. -/
def siteOp {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    (n : ℕ) → Fin n → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0, k => Fin.elim0 k
  | n + 1, k => Fin.cases (kronMat (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) X)
      (fun k' => kronMat (siteOp X n k') (1 : Matrix (Fin d) (Fin d) ℂ)) k

lemma siteOp_conjTranspose {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (k : Fin n), (siteOp X n k)ᴴ = siteOp Xᴴ n k
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    refine Fin.cases ?_ ?_ k
    · change (kronMat 1 X)ᴴ = kronMat 1 Xᴴ
      rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
    · intro k'
      change (kronMat (siteOp X n k') 1)ᴴ = kronMat (siteOp Xᴴ n k') 1
      rw [kronMat_conjTranspose, Matrix.conjTranspose_one, siteOp_conjTranspose X n k']

lemma trace_matKronPower_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hAtr : A.trace = 1) :
    ∀ m : ℕ, (matKronPower A m).trace = 1
  | 0 => by
      change (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ).trace = 1
      rw [Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
  | j + 1 => by
      change (kronMat (matKronPower A j) A).trace = 1
      rw [kronMat_trace, trace_matKronPower_one hAtr j, hAtr, mul_one]

lemma trace_kronPower_siteOp {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hAtr : A.trace = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (k : Fin n), (matKronPower A n * siteOp X n k).trace = (A * X).trace
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    refine Fin.cases ?_ ?_ k
    · change (kronMat (matKronPower A n) A * kronMat 1 X).trace = (A * X).trace
      rw [kronMat_mul, Matrix.mul_one, kronMat_trace, trace_matKronPower_one hAtr n, one_mul]
    · intro k'
      change (kronMat (matKronPower A n) A * kronMat (siteOp X n k') 1).trace = (A * X).trace
      rw [kronMat_mul, Matrix.mul_one, kronMat_trace, hAtr, mul_one]
      exact trace_kronPower_siteOp hAtr X n k'

lemma trace_kronPower_siteOp_mul_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hAtr : A.trace = 1)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (k : Fin n),
      (matKronPower A n * (siteOp X n k * siteOp Y n k)).trace = (A * (X * Y)).trace
  | 0, k => Fin.elim0 k
  | n + 1, k => by
    refine Fin.cases ?_ ?_ k
    · change (kronMat (matKronPower A n) A * (kronMat 1 X * kronMat 1 Y)).trace = (A * (X * Y)).trace
      rw [kronMat_mul, Matrix.mul_one, kronMat_mul, Matrix.mul_one, kronMat_trace,
        trace_matKronPower_one hAtr n, one_mul]
    · intro k'
      change (kronMat (matKronPower A n) A * (kronMat (siteOp X n k') 1 * kronMat (siteOp Y n k') 1)).trace =
        (A * (X * Y)).trace
      rw [kronMat_mul, Matrix.mul_one, kronMat_mul, Matrix.mul_one, kronMat_trace, hAtr, mul_one]
      exact trace_kronPower_siteOp_mul_self hAtr X Y n k'

lemma trace_kronPower_siteOp_mul_ne {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hAtr : A.trace = 1)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (n : ℕ) (k l : Fin n), k ≠ l →
      (matKronPower A n * (siteOp X n k * siteOp Y n l)).trace = (A * X).trace * (A * Y).trace
  | 0, k, _, _ => Fin.elim0 k
  | n + 1, k, l, hkl => by
    revert hkl
    refine Fin.cases ?_ ?_ k
    · refine Fin.cases (fun h => absurd rfl h) (fun l' _ => ?_) l
      change (kronMat (matKronPower A n) A * (kronMat 1 X * kronMat (siteOp Y n l') 1)).trace = _
      rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one, kronMat_mul, kronMat_trace,
        trace_kronPower_siteOp hAtr Y n l', mul_comm]
    · intro k'
      refine Fin.cases (fun _ => ?_) (fun l' hne => ?_) l
      · change (kronMat (matKronPower A n) A * (kronMat (siteOp X n k') 1 * kronMat 1 Y)).trace = _
        rw [kronMat_mul, Matrix.mul_one, Matrix.one_mul, kronMat_mul, kronMat_trace,
          trace_kronPower_siteOp hAtr X n k']
      · have hk'l' : k' ≠ l' := fun h => hne (by rw [h])
        change (kronMat (matKronPower A n) A * (kronMat (siteOp X n k') 1 * kronMat (siteOp Y n l') 1)).trace = _
        rw [kronMat_mul, Matrix.mul_one, kronMat_mul, Matrix.mul_one, kronMat_trace, hAtr, mul_one]
        exact trace_kronPower_siteOp_mul_ne hAtr X Y n k' l' hk'l'

/-! ### 3. Pointwise `M_u` Operator Bound: `0 ≤ g(u) ≤ 1` and `f_n(g(u)) ≤ g_n(u)` -/

/-- Cauchy–Schwarz for density matrix expectation: `‖Tr(A X)‖² ≤ (A * X * Xᴴ).trace.re`
and `‖Tr(A X)‖² ≤ (A * Xᴴ * X).trace.re` for any `A : DensityMatrix d`. -/
lemma trace_mul_norm_sq_le {d : ℕ} (A : DensityMatrix d) (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖(A.mat * X).trace‖ ^ 2 ≤ (A.mat * (X * Xᴴ)).trace.re ∧
    ‖(A.mat * X).trace‖ ^ 2 ≤ (A.mat * (Xᴴ * X)).trace.re := by
  let hAH := A.posSemidef.isHermitian
  let U := hermEigUnitary hAH
  let a := hAH.eigenvalues
  have ha : ∀ i, 0 ≤ a i := fun i => A.posSemidef.eigenvalues_nonneg i
  have ha_sum : ∑ i : Fin d, a i = 1 := by
    have ht := A.trace_one
    rw [hermEig_spectral hAH, Matrix.trace_mul_cycle, hermEigUnitary_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum] at ht
    exact Complex.ofReal_injective ht
  let B : Matrix (Fin d) (Fin d) ℂ := Uᴴ * X * U
  have htr_AX : (A.mat * X).trace = ∑ i : Fin d, (a i : ℂ) * B i i := by
    rw [hermEig_spectral hAH]
    have h1 : (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * X).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) * B).trace := by
      dsimp only [B]
      calc (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * X).trace
          = (U * (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * X)).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * X * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * X * U)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => by simp [Matrix.diag_apply, Matrix.diagonal_mul]
  have hcs : ‖(A.mat * X).trace‖ ^ 2 ≤ ∑ i : Fin d, a i * ‖B i i‖ ^ 2 := by
    rw [htr_AX]
    have htri : ‖∑ i : Fin d, (a i : ℂ) * B i i‖ ≤ ∑ i : Fin d, Real.sqrt (a i) * (Real.sqrt (a i) * ‖B i i‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha i), ← mul_assoc, Real.mul_self_sqrt (ha i)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => Real.sqrt (a i))
      (fun i : Fin d => Real.sqrt (a i) * ‖B i i‖)
    have hL : ∑ i : Fin d, Real.sqrt (a i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (ha _)]; exact ha_sum
    have hR : ∑ i : Fin d, (Real.sqrt (a i) * ‖B i i‖) ^ 2 = ∑ i : Fin d, a i * ‖B i i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (ha i)]
    rw [hL, one_mul, hR] at hcs'
    exact hsq.trans hcs'
  have hXXh : (A.mat * (X * Xᴴ)).trace.re = ∑ i : Fin d, a i * ∑ j : Fin d, ‖B i j‖ ^ 2 := by
    rw [hermEig_spectral hAH]
    have h1 : (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (X * Xᴴ)).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) * (B * Bᴴ)).trace := by
      have hBB : B * Bᴴ = Uᴴ * (X * Xᴴ) * U := by
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul hAH, Matrix.one_mul]
      rw [hBB]
      calc (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (X * Xᴴ)).trace
          = (U * (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (X * Xᴴ))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (X * Xᴴ) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * (X * Xᴴ) * U)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_star_eq_norm_sq (B i j), ← Complex.ofReal_mul, Complex.ofReal_re]
  have hXhX : (A.mat * (Xᴴ * X)).trace.re = ∑ i : Fin d, a i * ∑ j : Fin d, ‖B j i‖ ^ 2 := by
    rw [hermEig_spectral hAH]
    have h1 : (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (Xᴴ * X)).trace =
        (Matrix.diagonal (fun i => (a i : ℂ)) * (Bᴴ * B)).trace := by
      have hBB : Bᴴ * B = Uᴴ * (Xᴴ * X) * U := by
        dsimp only [B]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul hAH, Matrix.one_mul]
      rw [hBB]
      calc (U * Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (Xᴴ * X)).trace
          = (U * (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (Xᴴ * X))).trace := by simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * Uᴴ * (Xᴴ * X) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => (a i : ℂ)) * (Uᴴ * (Xᴴ * X) * U)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
    rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul_eq_norm_sq (B j i), ← Complex.ofReal_mul, Complex.ofReal_re]
  constructor
  · rw [hXXh]
    exact hcs.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => sq_nonneg ‖B i j‖) (Finset.mem_univ i)) (ha i))
  · rw [hXhX]
    exact hcs.trans (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => sq_nonneg ‖B j i‖) (Finset.mem_univ i)) (ha i))

/-- Compression monotonicity: if `P` is an orthogonal projection (`P = V * Vᴴ`, `Vᴴ * V = 1`)
and `S` is PSD with `P * S * P = S`, then `Tr(S * (P Y P) (P Y P)ᴴ) ≤ Tr(S * Y Yᴴ)` and
`Tr(S * (P Y P)ᴴ (P Y P)) ≤ Tr(S * Yᴴ Y)`. -/
lemma trace_mul_compress_le {d r : ℕ} {S : Matrix (Fin d) (Fin d) ℂ} (hS : S.PosSemidef)
    (V : Matrix (Fin d) (Fin r) ℂ) (hV : Vᴴ * V = 1) (hPS : (V * Vᴴ) * S * (V * Vᴴ) = S)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    let Yr := Vᴴ * Y * V
    let Sr := Vᴴ * S * V
    (Sr * (Yr * Yrᴴ)).trace.re ≤ (S * (Y * Yᴴ)).trace.re ∧
    (Sr * (Yrᴴ * Yr)).trace.re ≤ (S * (Yᴴ * Y)).trace.re := by
  intro Yr Sr
  have hP_le : (1 - V * Vᴴ).PosSemidef := by
    have hH : (1 - V * Vᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hsq : (1 - V * Vᴴ) * (1 - V * Vᴴ) = 1 - V * Vᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
      have h4 : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
        calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
      rw [h4]; abel
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hH, fun x => ?_⟩
    have h1 : star x ⬝ᵥ (1 - V * Vᴴ).mulVec x =
        star ((1 - V * Vᴴ).mulVec x) ⬝ᵥ (1 - V * Vᴴ).mulVec x := by
      have hst : star ((1 - V * Vᴴ).mulVec x) = star x ᵥ* (1 - V * Vᴴ) := by
        rw [Matrix.star_mulVec, hH.eq]
      rw [hst, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hsq]
    rw [h1]; exact dotProduct_star_self_nonneg _
  have h1 : (Sr * (Yr * Yrᴴ)).trace = (S * (Y * (V * Vᴴ) * Yᴴ)).trace := by
    have hS_eq : V * Sr * Vᴴ = S := by simpa only [Sr, Matrix.mul_assoc] using hPS
    calc (Sr * (Yr * Yrᴴ)).trace
        = ((Sr * (Vᴴ * Y * (V * Vᴴ) * Yᴴ)) * V).trace := by
            dsimp only [Yr]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = (V * (Sr * (Vᴴ * Y * (V * Vᴴ) * Yᴴ))).trace := Matrix.trace_mul_comm _ V
      _ = ((V * Sr * Vᴴ) * (Y * (V * Vᴴ) * Yᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * (Y * (V * Vᴴ) * Yᴴ)).trace := by rw [hS_eq]
  have h2 : (Sr * (Yrᴴ * Yr)).trace = (S * (Yᴴ * (V * Vᴴ) * Y)).trace := by
    have hS_eq : V * Sr * Vᴴ = S := by simpa only [Sr, Matrix.mul_assoc] using hPS
    calc (Sr * (Yrᴴ * Yr)).trace
        = ((Sr * (Vᴴ * Yᴴ * (V * Vᴴ) * Y)) * V).trace := by
            dsimp only [Yr]
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
      _ = (V * (Sr * (Vᴴ * Yᴴ * (V * Vᴴ) * Y))).trace := Matrix.trace_mul_comm _ V
      _ = ((V * Sr * Vᴴ) * (Yᴴ * (V * Vᴴ) * Y)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * (Yᴴ * (V * Vᴴ) * Y)).trace := by rw [hS_eq]
  constructor
  · rw [h1, ← sub_nonneg, ← Complex.sub_re, ← Matrix.trace_sub]
    have hdiff : S * (Y * Yᴴ) - S * (Y * (V * Vᴴ) * Yᴴ) = S * (Y * (1 - V * Vᴴ) * Yᴴ) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hdiff]
    have hpsd : (Y * (1 - V * Vᴴ) * Yᴴ).PosSemidef := by
      simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj hP_le Yᴴ
    exact trace_mul_posSemidef_re_nonneg hS hpsd
  · rw [h2, ← sub_nonneg, ← Complex.sub_re, ← Matrix.trace_sub]
    have hdiff : S * (Yᴴ * Y) - S * (Yᴴ * (V * Vᴴ) * Y) = S * (Yᴴ * (1 - V * Vᴴ) * Y) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hdiff]
    exact trace_mul_posSemidef_re_nonneg hS (posSemidef_conj hP_le Y)

set_option maxHeartbeats 800000 in
/-- **Pointwise `M_u` operator inequality (eq. (11) & `0 ≤ g(u) ≤ 1`):**
For any `A, B : DensityMatrix d`, `q ∈ (0, 1)`, `u ∈ [0, 1]`, and `n ≥ 1`:
1. `0 ≤ g(u) ≤ 1`,
2. `f_n(g(u)) ≤ g_n(u)`. -/
theorem binaryMixG_bounds_and_kronPower_ge {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (0 ≤ binaryMixG A B hq0 hq1 u ∧ binaryMixG A B hq0 hq1 u ≤ 1) ∧
    scalarRepetition n (binaryMixG A B hq0 hq1 u) ≤
      binaryMixG (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1 u := by
  let V := pairSuppIso A B
  have hV : Vᴴ * V = 1 := pairSuppIso_mul_self A B
  have hproj := pairSuppIso_proj_eq A B
  let Ar := pairCorestrictA A B
  let Br := pairCorestrictB A B
  let Sr := (mixDensity q hq0.le hq1.le Ar Br).mat
  have hSr := pairCorestrictMix_posDef A B hq0 hq1
  let U := hermEigUnitary hSr.isHermitian
  let lam := hSr.isHermitian.eigenvalues
  let Hr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • (Ar.mat - Br.mat)
  let Heig := Uᴴ * Hr * U
  let w : Fin (pairSuppRank A B) → Fin (pairSuppRank A B) → ℝ :=
    fun i j => ((1 + u) * lam i + (1 - u) * lam j) / 2
  have hw_pos : ∀ i j, 0 < w i j := fun i j => by
    dsimp only [w]
    have hi := hSr.eigenvalues_pos i
    have hj := hSr.eigenvalues_pos j
    nlinarith
  -- Construct `X_r = M_u⁻¹(H_r)` on `supp(S)` and extend to `X = V * X_r * Vᴴ` on `ℂ^d`.
  let Xeig : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    Matrix.of fun i j => ((w i j)⁻¹ : ℂ) * Heig i j
  let Xr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ := U * Xeig * Uᴴ
  let X : Matrix (Fin d) (Fin d) ℂ := V * Xr * Vᴴ
  set g := binaryMixG A B hq0 hq1 u
  have hg_nn : 0 ≤ g := by
    unfold g binaryMixG
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) (div_nonneg zero_le_two (by have := hw_pos i j; dsimp only [w] at this; linarith))
  -- Key eigenbasis identities for `X_r`:
  -- (a) `((1+u)/2) Sr * Xr + ((1-u)/2) Xr * Sr = Hr`
  have hMu_Xr : (((1 + u) / 2 : ℝ) : ℂ) • (Sr * Xr) + (((1 - u) / 2 : ℝ) : ℂ) • (Xr * Sr) = Hr := by
    have hU_l := hermEigUnitary_mul_self hSr.isHermitian
    have hU_r := hermEigUnitary_self_mul hSr.isHermitian
    have hspec : Sr = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := hermEig_spectral hSr.isHermitian
    have h1 : Sr * Xr = U * (Matrix.diagonal (fun i => (lam i : ℂ)) * Xeig) * Uᴴ := by
      rw [hspec]; dsimp only [Xr]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul]
    have h2 : Xr * Sr = U * (Xeig * Matrix.diagonal (fun i => (lam i : ℂ))) * Uᴴ := by
      rw [hspec]; dsimp only [Xr]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU_l, Matrix.one_mul]
    have hmid : (((1 + u) / 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (lam i : ℂ)) * Xeig) +
        (((1 - u) / 2 : ℝ) : ℂ) • (Xeig * Matrix.diagonal (fun i => (lam i : ℂ))) = Heig := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Xeig, Matrix.of_apply, smul_eq_mul]
      have hfactor : (((1 + u) / 2 : ℝ) : ℂ) * ((lam i : ℂ) * (((w i j)⁻¹ : ℂ) * Heig i j)) +
          (((1 - u) / 2 : ℝ) : ℂ) * (((w i j)⁻¹ : ℂ) * Heig i j * (lam j : ℂ)) =
          ((w i j : ℂ) * ((w i j)⁻¹ : ℂ)) * Heig i j := by
        dsimp only [w]; push_cast; ring
      rw [hfactor, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos i j).ne'), one_mul]
    calc (((1 + u) / 2 : ℝ) : ℂ) • (Sr * Xr) + (((1 - u) / 2 : ℝ) : ℂ) • (Xr * Sr)
        = U * ((((1 + u) / 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (lam i : ℂ)) * Xeig) +
            (((1 - u) / 2 : ℝ) : ℂ) • (Xeig * Matrix.diagonal (fun i => (lam i : ℂ)))) * Uᴴ := by
          rw [h1, h2]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
      _ = U * Heig * Uᴴ := by rw [hmid]
      _ = (U * Uᴴ) * Hr * (U * Uᴴ) := by dsimp only [Heig]; simp only [Matrix.mul_assoc]
      _ = Hr := by rw [hU_r, Matrix.one_mul, Matrix.mul_one]
  -- (b) `(Sr * Xr).trace = 0`
  have htr_SX : (Sr * Xr).trace = 0 := by
    have htr := congrArg Matrix.trace hMu_Xr
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm Xr Sr] at htr
    have hHr_tr : Hr.trace = 0 := by
      simp [Hr, Matrix.trace_smul, Matrix.trace_sub, Ar.trace_one, Br.trace_one]
    rw [hHr_tr, ← add_smul] at htr
    have h1 : (((1 + u) / 2 : ℝ) : ℂ) + (((1 - u) / 2 : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_add]; norm_cast; ring
    rw [h1, one_smul] at htr
    exact htr
  -- (c) `(Hr * Xr).trace = g` and `(Hr * Xrᴴ).trace = g`
  have hHr_herm : Hr.IsHermitian := by
    have hdiff := Ar.posSemidef.isHermitian.sub Br.posSemidef.isHermitian
    ext i j
    simp only [Hr, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have := congrFun (congrFun hdiff.eq i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg ((Real.sqrt (q * (1 - q)) : ℂ) * ·) this
  have hHeig_herm : Heig.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hHr_herm.eq, ← Matrix.mul_assoc]
  have htr_HXh : (Hr * Xrᴴ).trace = (g : ℂ) := by
    have h1 : (Hr * Xrᴴ).trace = (Heig * Xeigᴴ).trace := by
      have hXrh : Xrᴴ = U * Xeigᴴ * Uᴴ := by
        dsimp only [Xr]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      rw [hXrh]
      calc (Hr * (U * Xeigᴴ * Uᴴ)).trace
          = ((Hr * U * Xeigᴴ) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (Uᴴ * (Hr * U * Xeigᴴ)).trace := Matrix.trace_mul_comm _ Uᴴ
        _ = (Heig * Xeigᴴ).trace := by dsimp only [Heig]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace]
    change ∑ i, (Heig * Xeigᴴ) i i = ((∑ i, ∑ j, Complex.normSq (Heig i j) *
      (2 / ((1 + u) * lam i + (1 - u) * lam j)) : ℝ) : ℂ)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Xeig, Matrix.of_apply, Complex.ofReal_mul]
    rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal]
    have hmul : Heig i j * (((w i j : ℂ)⁻¹) * (starRingEnd ℂ) (Heig i j)) =
        (Complex.normSq (Heig i j) : ℂ) * ((2 / ((1 + u) * lam i + (1 - u) * lam j) : ℝ) : ℂ) := by
      have hw_inv : ((w i j : ℂ)⁻¹) = ((2 / ((1 + u) * lam i + (1 - u) * lam j) : ℝ) : ℂ) := by
        dsimp only [w]
        rw [← Complex.ofReal_inv]
        congr 1; field_simp
      rw [hw_inv, mul_left_comm, Complex.mul_conj, mul_comm]
    exact hmul
  have htr_HX : (Hr * Xr).trace = (g : ℂ) := by
    have hconj := congrArg star htr_HXh
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hHr_herm.eq, Matrix.trace_mul_comm, Complex.star_def, Complex.conj_ofReal] at hconj
    exact hconj
  -- (d) `((1+u)/2) Tr(Sr Xr Xrᴴ) + ((1-u)/2) Tr(Sr Xrᴴ Xr) = g`
  have hquad_Xr : ((1 + u) / 2) * (Sr * (Xr * Xrᴴ)).trace.re +
      ((1 - u) / 2) * (Sr * (Xrᴴ * Xr)).trace.re = g := by
    have hmul := congrArg (fun M => (M * Xrᴴ).trace) hMu_Xr
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, htr_HXh] at hmul
    have h1 : (Sr * Xr * Xrᴴ).trace = (Sr * (Xr * Xrᴴ)).trace := by simp only [Matrix.mul_assoc]
    have h2 : (Xr * Sr * Xrᴴ).trace = (Sr * (Xrᴴ * Xr)).trace := by
      calc (Xr * Sr * Xrᴴ).trace = (Xrᴴ * (Xr * Sr)).trace := Matrix.trace_mul_comm _ _
        _ = (Xrᴴ * Xr * Sr).trace := by simp only [Matrix.mul_assoc]
        _ = (Sr * (Xrᴴ * Xr)).trace := Matrix.trace_mul_comm _ _
    rw [h1, h2] at hmul
    have hre := congrArg Complex.re hmul
    simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    exact hre
  -- Lift traces from `Ar, Br, Sr, Xr` to `A, B, S, X`.
  have hlift : ∀ (M : Matrix (Fin d) (Fin d) ℂ) (Z : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ),
      (M * (V * Z * Vᴴ)).trace = ((Vᴴ * M * V) * Z).trace := fun M Z => by
    calc (M * (V * Z * Vᴴ)).trace = ((M * V * Z) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (M * V * Z)).trace := Matrix.trace_mul_comm _ Vᴴ
      _ = ((Vᴴ * M * V) * Z).trace := by simp only [Matrix.mul_assoc]
  have htr_AX_eq : (A.mat * X).trace = (Ar.mat * Xr).trace := hlift A.mat Xr
  have htr_BX_eq : (B.mat * X).trace = (Br.mat * Xr).trace := hlift B.mat Xr
  have htr_AXXh : (A.mat * (X * Xᴴ)).trace = (Ar.mat * (Xr * Xrᴴ)).trace := by
    have hXXh : X * Xᴴ = V * (Xr * Xrᴴ) * Vᴴ := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hXXh]; exact hlift A.mat (Xr * Xrᴴ)
  have htr_AXhX : (A.mat * (Xᴴ * X)).trace = (Ar.mat * (Xrᴴ * Xr)).trace := by
    have hXhX : Xᴴ * X = V * (Xrᴴ * Xr) * Vᴴ := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hXhX]; exact hlift A.mat (Xrᴴ * Xr)
  have htr_BXXh : (B.mat * (X * Xᴴ)).trace = (Br.mat * (Xr * Xrᴴ)).trace := by
    have hXXh : X * Xᴴ = V * (Xr * Xrᴴ) * Vᴴ := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hXXh]; exact hlift B.mat (Xr * Xrᴴ)
  have htr_BXhX : (B.mat * (Xᴴ * X)).trace = (Br.mat * (Xrᴴ * Xr)).trace := by
    have hXhX : Xᴴ * X = V * (Xrᴴ * Xr) * Vᴴ := by
      dsimp only [X]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
    rw [hXhX]; exact hlift B.mat (Xrᴴ * Xr)
  -- Solve for `Tr(A X)` and `Tr(B X)`:
  have hlin1 : (q : ℂ) * (A.mat * X).trace + ((1 - q : ℝ) : ℂ) * (B.mat * X).trace = 0 := by
    rw [htr_AX_eq, htr_BX_eq]
    have h := htr_SX
    simp only [Sr, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul] at h
    exact h
  have hlin2 : (Real.sqrt (q * (1 - q)) : ℂ) * ((A.mat * X).trace - (B.mat * X).trace) = (g : ℂ) := by
    rw [htr_AX_eq, htr_BX_eq, ← Matrix.trace_sub, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.sub_mul, ← Matrix.smul_mul]
    exact htr_HX
  have hq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hsqrt_ne : (Real.sqrt (q * (1 - q)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq_pos).ne'
  have hAX_val : (A.mat * X).trace = ((Real.sqrt ((1 - q) / q) * g : ℝ) : ℂ) := by
    have hdiff : (A.mat * X).trace - (B.mat * X).trace = (g : ℂ) / (Real.sqrt (q * (1 - q)) : ℂ) :=
      eq_div_of_mul_eq hsqrt_ne (by rw [mul_comm]; exact hlin2)
    have hA_eq : (A.mat * X).trace = ((1 - q : ℝ) : ℂ) * ((g : ℂ) / (Real.sqrt (q * (1 - q)) : ℂ)) := by
      have h1 : (A.mat * X).trace = ((q : ℂ) * (A.mat * X).trace + ((1 - q : ℝ) : ℂ) * (B.mat * X).trace) +
          ((1 - q : ℝ) : ℂ) * ((A.mat * X).trace - (B.mat * X).trace) := by push_cast; ring
      rw [h1, hlin1, zero_add, hdiff]
    rw [hA_eq]
    have hreal : (1 - q) / Real.sqrt (q * (1 - q)) = Real.sqrt ((1 - q) / q) := by
      rw [Real.sqrt_div (sub_nonneg.mpr hq1.le), Real.sqrt_mul hq0.le]
      have h1q : Real.sqrt (1 - q) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hq1)).ne'
      have hsq : Real.sqrt (1 - q) ^ 2 = 1 - q := Real.sq_sqrt (sub_nonneg.mpr hq1.le)
      field_simp [h1q, (Real.sqrt_pos.mpr hq0).ne']; linarith
    rw [← hreal]; push_cast; ring
  have hBX_val : (B.mat * X).trace = ((-(Real.sqrt (q / (1 - q)) * g) : ℝ) : ℂ) := by
    have hdiff : (A.mat * X).trace - (B.mat * X).trace = (g : ℂ) / (Real.sqrt (q * (1 - q)) : ℂ) :=
      eq_div_of_mul_eq hsqrt_ne (by rw [mul_comm]; exact hlin2)
    have hB_eq : (B.mat * X).trace = -(q : ℂ) * ((g : ℂ) / (Real.sqrt (q * (1 - q)) : ℂ)) := by
      have h1 : (B.mat * X).trace = ((q : ℂ) * (A.mat * X).trace + ((1 - q : ℝ) : ℂ) * (B.mat * X).trace) -
          (q : ℂ) * ((A.mat * X).trace - (B.mat * X).trace) := by push_cast; ring
      rw [h1, hlin1, zero_sub, hdiff]; ring
    rw [hB_eq]
    have hreal : q / Real.sqrt (q * (1 - q)) = Real.sqrt (q / (1 - q)) := by
      rw [Real.sqrt_div hq0.le, Real.sqrt_mul hq0.le]
      have hq' : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
      field_simp [hq', (Real.sqrt_pos.mpr (sub_pos.mpr hq1)).ne']; linarith
    rw [← hreal]; push_cast; ring
  have havg_sq : q * ‖(A.mat * X).trace‖ ^ 2 + (1 - q) * ‖(B.mat * X).trace‖ ^ 2 = g ^ 2 := by
    rw [hAX_val, hBX_val, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, neg_sq, mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq1.le) hq0.le),
      Real.sq_sqrt (div_nonneg hq0.le (sub_nonneg.mpr hq1.le))]
    field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
  -- Part 1: `g ^ 2 ≤ g`, hence `g ≤ 1`.
  have hg_le1 : g ≤ 1 := by
    have hcsA := trace_mul_norm_sq_le A X
    have hcsB := trace_mul_norm_sq_le B X
    have hSXXh : (Sr * (Xr * Xrᴴ)).trace.re =
        q * (A.mat * (X * Xᴴ)).trace.re + (1 - q) * (B.mat * (X * Xᴴ)).trace.re := by
      rw [htr_AXXh, htr_BXXh]
      simp [Sr, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
    have hSXhX : (Sr * (Xrᴴ * Xr)).trace.re =
        q * (A.mat * (Xᴴ * X)).trace.re + (1 - q) * (B.mat * (Xᴴ * X)).trace.re := by
      rw [htr_AXhX, htr_BXhX]
      simp [Sr, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
    have h1 : g ^ 2 ≤ (Sr * (Xr * Xrᴴ)).trace.re := by rw [← havg_sq, hSXXh]; nlinarith [hcsA.1, hcsB.1]
    have h2 : g ^ 2 ≤ (Sr * (Xrᴴ * Xr)).trace.re := by rw [← havg_sq, hSXhX]; nlinarith [hcsA.2, hcsB.2]
    have hgsq : g ^ 2 ≤ g := by rw [← hquad_Xr]; nlinarith
    nlinarith
  refine ⟨⟨hg_nn, hg_le1⟩, ?_⟩
  -- Part 2: `f_n(g) ≤ g_n` using additive test operator `Y = ∑ k, siteOp X n k`.
  rcases eq_or_lt_of_le hg_nn with hg0 | hg_pos
  · rw [← hg0, scalarRepetition, mul_zero, zero_div]
    unfold binaryMixG
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) (div_nonneg zero_le_two (by
        have hi := (pairCorestrictMix_posDef (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1).eigenvalues_pos i
        have hj := (pairCorestrictMix_posDef (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1).eigenvalues_pos j
        nlinarith))
  let An := matKronPowerDensity A n
  let Bn := matKronPowerDensity B n
  let Sn := mixDensity q hq0.le hq1.le An Bn
  let Vn := pairSuppIso An Bn
  have hVn : Vnᴴ * Vn = 1 := pairSuppIso_mul_self An Bn
  have hprojn := pairSuppIso_proj_eq An Bn
  let Arn := pairCorestrictA An Bn
  let Brn := pairCorestrictB An Bn
  let Srn := (mixDensity q hq0.le hq1.le Arn Brn).mat
  have hSrn := pairCorestrictMix_posDef An Bn hq0 hq1
  let Un := hermEigUnitary hSrn.isHermitian
  let lamn := hSrn.isHermitian.eigenvalues
  let Hrn : Matrix (Fin (pairSuppRank An Bn)) (Fin (pairSuppRank An Bn)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • (Arn.mat - Brn.mat)
  let Y : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ := ∑ k : Fin n, siteOp X n k
  let Yt : Matrix (Fin (pairSuppRank An Bn)) (Fin (pairSuppRank An Bn)) ℂ := Vnᴴ * Y * Vn
  -- (i) `(Hrn * Yt).trace = n * g`
  have hpair_n : (Hrn * Yt).trace = (((n : ℝ) * g : ℝ) : ℂ) := by
    have hHn : Vn * Hrn * Vnᴴ = (Real.sqrt (q * (1 - q)) : ℂ) • (An.mat - Bn.mat) := by
      simp only [Hrn, Arn, Brn, pairCorestrictA, pairCorestrictB, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_sub, Matrix.sub_mul]
      have hAn' : Vn * (Vnᴴ * An.mat * Vn) * Vnᴴ = An.mat := by simpa only [Matrix.mul_assoc] using hprojn.1
      have hBn' : Vn * (Vnᴴ * Bn.mat * Vn) * Vnᴴ = Bn.mat := by simpa only [Matrix.mul_assoc] using hprojn.2
      rw [hAn', hBn']
    have h1 : (Hrn * Yt).trace = (((Real.sqrt (q * (1 - q)) : ℂ) • (An.mat - Bn.mat)) * Y).trace := by
      rw [← hHn]; dsimp only [Yt]
      calc (Hrn * (Vnᴴ * Y * Vn)).trace = ((Hrn * (Vnᴴ * Y)) * Vn).trace := by simp only [Matrix.mul_assoc]
        _ = (Vn * (Hrn * (Vnᴴ * Y))).trace := Matrix.trace_mul_comm _ Vn
        _ = (Vn * Hrn * Vnᴴ * Y).trace := by simp only [Matrix.mul_assoc]
    rw [h1]
    dsimp only [Y]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ k : Fin n, (((Real.sqrt (q * (1 - q)) : ℂ) • (An.mat - Bn.mat)) * siteOp X n k).trace = (g : ℂ) := by
      intro k
      rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
        matKronPowerDensity_mat, matKronPowerDensity_mat,
        trace_kronPower_siteOp A.trace_one X n k, trace_kronPower_siteOp B.trace_one X n k]
      exact hlin2
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast]
  -- (ii) Upper bound on `⟨Yt, M_{u,n}(Yt)⟩ ≤ n * g + n * (n - 1) * g^2`.
  have hPSn : (Vn * Vnᴴ) * Sn.mat * (Vn * Vnᴴ) = Sn.mat := by
    simp only [Sn, mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hprojn.1, hprojn.2]
  have hcomp := trace_mul_compress_le Sn.posSemidef Vn hVn hPSn Y
  have hSrn_eq : Vnᴴ * Sn.mat * Vn = Srn := by
    simp [Sn, Srn, mixDensity, Arn, Brn, pairCorestrictA, pairCorestrictB, Vn,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hSrn_eq] at hcomp
  have hAXh_val : (A.mat * Xᴴ).trace = ((Real.sqrt ((1 - q) / q) * g : ℝ) : ℂ) := by
    have h := congrArg star hAX_val
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.posSemidef.isHermitian.eq,
      Matrix.trace_mul_comm, Complex.star_def, Complex.conj_ofReal] at h
    exact h
  have hBXh_val : (B.mat * Xᴴ).trace = ((-(Real.sqrt (q / (1 - q)) * g) : ℝ) : ℂ) := by
    have h := congrArg star hBX_val
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, B.posSemidef.isHermitian.eq,
      Matrix.trace_mul_comm, Complex.star_def, Complex.conj_ofReal] at h
    exact h
  have hquad_Y : ((1 + u) / 2) * (Sn.mat * (Y * Yᴴ)).trace.re +
      ((1 - u) / 2) * (Sn.mat * (Yᴴ * Y)).trace.re = (n : ℝ) * g + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2 := by
    have hYYh : (Sn.mat * (Y * Yᴴ)).trace.re =
        (n : ℝ) * (Sr * (Xr * Xrᴴ)).trace.re + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2 := by
      have hYh : Yᴴ = ∑ l : Fin n, siteOp Xᴴ n l := by
        dsimp only [Y]; rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun l _ => siteOp_conjTranspose X n l
      have hexp : Sn.mat * (Y * Yᴴ) = ∑ k : Fin n, ∑ l : Fin n, Sn.mat * (siteOp X n k * siteOp Xᴴ n l) := by
        rw [hYh]; dsimp only [Y]
        simp_rw [Matrix.sum_mul, Matrix.mul_sum]
      rw [hexp, Matrix.trace_sum, Complex.re_sum]
      have hsplit : ∀ k : Fin n,
          (∑ l : Fin n, Sn.mat * (siteOp X n k * siteOp Xᴴ n l)).trace.re =
          (Sr * (Xr * Xrᴴ)).trace.re + ((n : ℝ) - 1) * g ^ 2 := fun k => by
        rw [Matrix.trace_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hdiag : (Sn.mat * (siteOp X n k * siteOp Xᴴ n k)).trace.re = (Sr * (Xr * Xrᴴ)).trace.re := by
          simp only [Sn, An, Bn, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            matKronPowerDensity_mat, trace_kronPower_siteOp_mul_self A.trace_one,
            trace_kronPower_siteOp_mul_self B.trace_one, htr_AXXh, htr_BXXh, Sr]
        have hoff : ∀ l ∈ Finset.univ.erase k,
            (Sn.mat * (siteOp X n k * siteOp Xᴴ n l)).trace.re = g ^ 2 := fun l hl => by
          have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
          simp only [Sn, An, Bn, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            matKronPowerDensity_mat, trace_kronPower_siteOp_mul_ne A.trace_one _ _ n k l hkl,
            trace_kronPower_siteOp_mul_ne B.trace_one _ _ n k l hkl,
            hAX_val, hAXh_val, hBX_val, hBXh_val, smul_eq_mul]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_add, Complex.ofReal_re]
          have h1 : Real.sqrt ((1 - q) / q) * g * (Real.sqrt ((1 - q) / q) * g) = ((1 - q) / q) * g ^ 2 := by
            have := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq1.le) hq0.le); nlinarith
          have h2 : -(Real.sqrt (q / (1 - q)) * g) * -(Real.sqrt (q / (1 - q)) * g) = (q / (1 - q)) * g ^ 2 := by
            have := Real.sq_sqrt (div_nonneg hq0.le (sub_nonneg.mpr hq1.le)); nlinarith
          rw [h1, h2]; field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hYhY : (Sn.mat * (Yᴴ * Y)).trace.re =
        (n : ℝ) * (Sr * (Xrᴴ * Xr)).trace.re + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2 := by
      have hYh : Yᴴ = ∑ k : Fin n, siteOp Xᴴ n k := by
        dsimp only [Y]; rw [Matrix.conjTranspose_sum]
        exact Finset.sum_congr rfl fun k _ => siteOp_conjTranspose X n k
      have hexp : Sn.mat * (Yᴴ * Y) = ∑ k : Fin n, ∑ l : Fin n, Sn.mat * (siteOp Xᴴ n k * siteOp X n l) := by
        rw [hYh]; dsimp only [Y]
        simp_rw [Matrix.sum_mul, Matrix.mul_sum]
      rw [hexp, Matrix.trace_sum, Complex.re_sum]
      have hsplit : ∀ k : Fin n,
          (∑ l : Fin n, Sn.mat * (siteOp Xᴴ n k * siteOp X n l)).trace.re =
          (Sr * (Xrᴴ * Xr)).trace.re + ((n : ℝ) - 1) * g ^ 2 := fun k => by
        rw [Matrix.trace_sum, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        have hdiag : (Sn.mat * (siteOp Xᴴ n k * siteOp X n k)).trace.re = (Sr * (Xrᴴ * Xr)).trace.re := by
          simp only [Sn, An, Bn, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            matKronPowerDensity_mat, trace_kronPower_siteOp_mul_self A.trace_one,
            trace_kronPower_siteOp_mul_self B.trace_one, htr_AXhX, htr_BXhX, Sr]
        have hoff : ∀ l ∈ Finset.univ.erase k,
            (Sn.mat * (siteOp Xᴴ n k * siteOp X n l)).trace.re = g ^ 2 := fun l hl => by
          have hkl : k ≠ l := (Finset.ne_of_mem_erase hl).symm
          simp only [Sn, An, Bn, mixDensity, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
            matKronPowerDensity_mat, trace_kronPower_siteOp_mul_ne A.trace_one _ _ n k l hkl,
            trace_kronPower_siteOp_mul_ne B.trace_one _ _ n k l hkl,
            hAX_val, hAXh_val, hBX_val, hBXh_val, smul_eq_mul]
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_add, Complex.ofReal_re]
          have h1 : Real.sqrt ((1 - q) / q) * g * (Real.sqrt ((1 - q) / q) * g) = ((1 - q) / q) * g ^ 2 := by
            have := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hq1.le) hq0.le); nlinarith
          have h2 : -(Real.sqrt (q / (1 - q)) * g) * -(Real.sqrt (q / (1 - q)) * g) = (q / (1 - q)) * g ^ 2 := by
            have := Real.sq_sqrt (div_nonneg hq0.le (sub_nonneg.mpr hq1.le)); nlinarith
          rw [h1, h2]; field_simp [hq0.ne', (sub_pos.mpr hq1).ne']; ring
        rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
      simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hYYh, hYhY]; nlinarith [hquad_Xr]
  have hYt_quad_le : ((1 + u) / 2) * (Srn * (Yt * Ytᴴ)).trace.re +
      ((1 - u) / 2) * (Srn * (Ytᴴ * Yt)).trace.re ≤ (n : ℝ) * g + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2 := by
    rw [← hquad_Y]
    nlinarith [hcomp.1, hcomp.2, hu0, hu1]
  -- (iii) Cauchy–Schwarz in the eigenbasis `Un` of `Srn`: `(n * g)^2 ≤ g_n * ⟨Yt, M_{u,n}(Yt)⟩`.
  let Hneig := Unᴴ * Hrn * Un
  let Yneig := Unᴴ * Yt * Un
  let wn : Fin (pairSuppRank An Bn) → Fin (pairSuppRank An Bn) → ℝ :=
    fun i j => ((1 + u) * lamn i + (1 - u) * lamn j) / 2
  have hwn_pos : ∀ i j, 0 < wn i j := fun i j => by
    dsimp only [wn]; nlinarith [hSrn.eigenvalues_pos i, hSrn.eigenvalues_pos j]
  have hquad_eig : ((1 + u) / 2) * (Srn * (Yt * Ytᴴ)).trace.re +
      ((1 - u) / 2) * (Srn * (Ytᴴ * Yt)).trace.re =
      ∑ i, ∑ j, wn i j * Complex.normSq (Yneig i j) := by
    have hUn_r := hermEigUnitary_self_mul hSrn.isHermitian
    have h1 : (Srn * (Yt * Ytᴴ)).trace.re = ∑ i, ∑ j, lamn i * Complex.normSq (Yneig i j) := by
      have hYY : Yneig * Yneigᴴ = Unᴴ * (Yt * Ytᴴ) * Un := by
        dsimp only [Yneig]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Un Unᴴ, hUn_r, Matrix.one_mul]
      have htr : (Srn * (Yt * Ytᴴ)).trace = (Matrix.diagonal (fun i => (lamn i : ℂ)) * (Yneig * Yneigᴴ)).trace := by
        have hspec : Srn = Un * Matrix.diagonal (fun i => (lamn i : ℂ)) * Unᴴ := hermEig_spectral hSrn.isHermitian
        rw [hspec, hYY]
        calc (Un * Matrix.diagonal (fun i => (lamn i : ℂ)) * Unᴴ * (Yt * Ytᴴ)).trace
            = (Un * (Matrix.diagonal (fun i => (lamn i : ℂ)) * Unᴴ * (Yt * Ytᴴ))).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun i => (lamn i : ℂ)) * Unᴴ * (Yt * Ytᴴ) * Un).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun i => (lamn i : ℂ)) * (Unᴴ * (Yt * Ytᴴ) * Un)).trace := by simp only [Matrix.mul_assoc]
      rw [htr, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h2 : (Srn * (Ytᴴ * Yt)).trace.re = ∑ i, ∑ j, lamn j * Complex.normSq (Yneig i j) := by
      have hYY : Yneigᴴ * Yneig = Unᴴ * (Ytᴴ * Yt) * Un := by
        dsimp only [Yneig]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Un Unᴴ, hUn_r, Matrix.one_mul]
      have htr : (Srn * (Ytᴴ * Yt)).trace = (Matrix.diagonal (fun j => (lamn j : ℂ)) * (Yneigᴴ * Yneig)).trace := by
        have hspec : Srn = Un * Matrix.diagonal (fun j => (lamn j : ℂ)) * Unᴴ := hermEig_spectral hSrn.isHermitian
        rw [hspec, hYY]
        calc (Un * Matrix.diagonal (fun j => (lamn j : ℂ)) * Unᴴ * (Ytᴴ * Yt)).trace
            = (Un * (Matrix.diagonal (fun j => (lamn j : ℂ)) * Unᴴ * (Ytᴴ * Yt))).trace := by simp only [Matrix.mul_assoc]
          _ = (Matrix.diagonal (fun j => (lamn j : ℂ)) * Unᴴ * (Ytᴴ * Yt) * Un).trace := Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal (fun j => (lamn j : ℂ)) * (Unᴴ * (Ytᴴ * Yt) * Un)).trace := by simp only [Matrix.mul_assoc]
      rw [htr, Matrix.trace, Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm ((starRingEnd ℂ) (Yneig i j)), Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [wn]; ring
  have hcs_n : ((n : ℝ) * g) ^ 2 ≤
      binaryMixG An Bn hq0 hq1 u * (∑ i, ∑ j, wn i j * Complex.normSq (Yneig i j)) := by
    have htr_eig : (Hrn * Yt).trace = ∑ p : Fin (pairSuppRank An Bn) × Fin (pairSuppRank An Bn),
        Hneig p.2 p.1 * Yneig p.1 p.2 := by
      have hUn_r := hermEigUnitary_self_mul hSrn.isHermitian
      have h1 : (Hrn * Yt).trace = (Hneig * Yneig).trace := by
        dsimp only [Hneig, Yneig]
        calc (Hrn * Yt).trace = (Hrn * (Un * Unᴴ) * (Yt * (Un * Unᴴ))).trace := by
              rw [hUn_r, Matrix.mul_one, Matrix.mul_one]
          _ = ((Hrn * (Un * Unᴴ) * Yt * Un) * Unᴴ).trace := by simp only [Matrix.mul_assoc]
          _ = (Unᴴ * (Hrn * (Un * Unᴴ) * Yt * Un)).trace := Matrix.trace_mul_comm _ Unᴴ
          _ = (Unᴴ * Hrn * Un * (Unᴴ * Yt * Un)).trace := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by simp [Matrix.diag_apply, Matrix.mul_apply]
    have hng_le : (n : ℝ) * g ≤ ∑ p : Fin (pairSuppRank An Bn) × Fin (pairSuppRank An Bn),
        (Real.sqrt (wn p.1 p.2)⁻¹ * ‖Hneig p.2 p.1‖) * (Real.sqrt (wn p.1 p.2) * ‖Yneig p.1 p.2‖) := by
      have hre := congrArg Complex.re hpair_n
      rw [htr_eig, Complex.ofReal_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_le_sum fun p _ => ?_
      have h1 : (Hneig p.2 p.1 * Yneig p.1 p.2).re ≤ ‖Hneig p.2 p.1‖ * ‖Yneig p.1 p.2‖ :=
        (Complex.re_le_norm _).trans (by rw [norm_mul])
      have hsq : Real.sqrt (wn p.1 p.2)⁻¹ * Real.sqrt (wn p.1 p.2) = 1 := by
        rw [← Real.sqrt_mul (inv_nonneg.mpr (hwn_pos p.1 p.2).le), inv_mul_cancel₀ (hwn_pos p.1 p.2).ne', Real.sqrt_one]
      calc (Hneig p.2 p.1 * Yneig p.1 p.2).re ≤ ‖Hneig p.2 p.1‖ * ‖Yneig p.1 p.2‖ := h1
        _ = (Real.sqrt (wn p.1 p.2)⁻¹ * Real.sqrt (wn p.1 p.2)) * (‖Hneig p.2 p.1‖ * ‖Yneig p.1 p.2‖) := by rw [hsq, one_mul]
        _ = (Real.sqrt (wn p.1 p.2)⁻¹ * ‖Hneig p.2 p.1‖) * (Real.sqrt (wn p.1 p.2) * ‖Yneig p.1 p.2‖) := by ring
    have hsq := (pow_le_pow_left₀ (by positivity) hng_le 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
    have hHrn_herm : Hrn.IsHermitian := by
      have hdiff := Arn.posSemidef.isHermitian.sub Brn.posSemidef.isHermitian
      ext i j
      simp only [Hrn, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have := congrFun (congrFun hdiff.eq i) j
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using
        congrArg ((Real.sqrt (q * (1 - q)) : ℂ) * ·) this
    have hHneig_herm : Hneig.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hHrn_herm.eq, ← Matrix.mul_assoc]
    have hL : ∑ p : Fin (pairSuppRank An Bn) × Fin (pairSuppRank An Bn),
        (Real.sqrt (wn p.1 p.2)⁻¹ * ‖Hneig p.2 p.1‖) ^ 2 = binaryMixG An Bn hq0 hq1 u := by
      rw [Fintype.sum_prod_type]
      unfold binaryMixG
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (hwn_pos i j).le), ← Complex.normSq_eq_norm_sq]
      have hsym : Complex.normSq (Hneig j i) = Complex.normSq (Hneig i j) := by
        have h := congrFun (congrFun hHneig_herm.eq i) j
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
        rw [← h, Complex.normSq_conj]
      rw [hsym]; dsimp only [wn, Hneig, Un, Srn, Hrn, lamn]; rw [inv_div]; ring
    have hR : ∑ p : Fin (pairSuppRank An Bn) × Fin (pairSuppRank An Bn),
        (Real.sqrt (wn p.1 p.2) * ‖Yneig p.1 p.2‖) ^ 2 =
        ∑ i, ∑ j, wn i j * Complex.normSq (Yneig i j) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hwn_pos i j).le, ← Complex.normSq_eq_norm_sq]
    rwa [hL, hR] at hsq
  have hgn_nn : 0 ≤ binaryMixG An Bn hq0 hq1 u := by
    unfold binaryMixG
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) (div_nonneg zero_le_two (by have := hwn_pos i j; dsimp only [wn] at this; linarith))
  rw [hquad_eig] at hYt_quad_le
  have hcomb : ((n : ℝ) * g) ^ 2 ≤ binaryMixG An Bn hq0 hq1 u * ((n : ℝ) * g + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2) :=
    hcs_n.trans (mul_le_mul_of_nonneg_left hYt_quad_le hgn_nn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hden_pos : 0 < 1 + ((n : ℝ) - 1) * g := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  unfold scalarRepetition
  rw [div_le_iff₀ hden_pos]
  have hfac : (n : ℝ) * g + (n : ℝ) * ((n : ℝ) - 1) * g ^ 2 = ((n : ℝ) * g) * (1 + ((n : ℝ) - 1) * g) := by ring
  rw [hfac] at hcomb
  nlinarith [mul_pos hn_pos hg_pos]

/-! ### 4. Integrated Repetition Bound `F(f_n(F⁻¹(a(q)))) ≤ a_n(q)` -/

lemma binaryMixLocalBkm_nonneg {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ binaryMixLocalBkm A B hq0 hq1 := by
  rw [lemma2_localBkm_eq_integral A B hq0 hq1]
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_
  unfold binaryMixG
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hi := (pairCorestrictMix_posDef A B hq0 hq1).eigenvalues_pos i
  have hj := (pairCorestrictMix_posDef A B hq0 hq1).eigenvalues_pos j
  exact mul_nonneg (Complex.normSq_nonneg _)
    (div_nonneg zero_le_two (by nlinarith [hu.1, hu.2]))

private lemma continuousOn_finset_sum_aux {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (t : Set ℝ)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun u => ∑ i ∈ s, f i u) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    have h1 : (fun u => ∑ i ∈ insert a s, f i u) = fun u => f a u + ∑ i ∈ s, f i u :=
      funext fun u => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma binaryMixG_continuousOn {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ContinuousOn (binaryMixG A B hq0 hq1) (Icc 0 1) := by
  unfold binaryMixG
  have hSr := pairCorestrictMix_posDef A B hq0 hq1
  refine continuousOn_finset_sum_aux Finset.univ _ _ fun i _ =>
    continuousOn_finset_sum_aux Finset.univ _ _ fun j _ => ?_
  refine continuousOn_const.mul (continuousOn_const.div ?_ fun u hu => ?_)
  · exact ((continuousOn_const.add continuousOn_id).mul continuousOn_const).add
      ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  · have hi := hSr.eigenvalues_pos i
    have hj := hSr.eigenvalues_pos j
    have h1 : 0 < (1 + u) * hSr.isHermitian.eigenvalues i := mul_pos (by linarith [hu.1]) hi
    have h2 : 0 ≤ (1 - u) * hSr.isHermitian.eigenvalues j := mul_nonneg (by linarith [hu.2]) hj.le
    change (1 + u) * hSr.isHermitian.eigenvalues i + (1 - u) * hSr.isHermitian.eigenvalues j ≠ 0
    linarith

set_option maxHeartbeats 400000 in
/-- **Integrated noncommutative repetition bound for binary mixtures:**
for any `A, B : DensityMatrix d`, `q ∈ (0, 1)`, and `n ≥ 1`,
`F(f_n(F⁻¹(a(q)))) ≤ a_n(q)`. -/
theorem binaryMixLocalBkm_kronPower_ge {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n) :
    curvatureF (scalarRepetition n (curvatureFInv (binaryMixLocalBkm A B hq0 hq1))) ≤
      binaryMixLocalBkm (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1 := by
  let a := binaryMixLocalBkm A B hq0 hq1
  let an := binaryMixLocalBkm (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1
  have ha_nn : 0 ≤ a := binaryMixLocalBkm_nonneg A B hq0 hq1
  have ha_le1 : a ≤ 1 := binaryMixLocalBkm_le_one A B hq0 hq1
  -- Boundary cases `a = 0` and `a = 1`.
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · change curvatureF (scalarRepetition n (curvatureFInv a)) ≤ an
    rw [show a = 0 from ha0.symm, curvatureFInv_zero, scalarRepetition, mul_zero, zero_div, curvatureF_zero]
    exact binaryMixLocalBkm_nonneg (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1
  rcases eq_or_lt_of_le ha_le1 with ha1 | ha_lt1
  · -- If `a = 1`, then `∫_0^1 g(u) du = 1` with `g(u) ≤ 1` and `g` continuous on `[0, 1]`, so `g ≡ 1`, `g_n ≡ 1`, `a_n = 1`.
    have hg_cont : ContinuousOn (binaryMixG A B hq0 hq1) (Icc 0 1) :=
      binaryMixG_continuousOn A B hq0 hq1
    have hg_eq1 : ∀ u ∈ Icc (0 : ℝ) 1, binaryMixG A B hq0 hq1 u = 1 := by
      by_contra hne
      push_neg at hne
      obtain ⟨u₀, hu₀, hne1⟩ := hne
      have hlt1 : binaryMixG A B hq0 hq1 u₀ < 1 :=
        lt_of_le_of_ne (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu₀.1 hu₀.2 hn).1.2 hne1
      have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        zero_lt_one hg_cont continuousOn_const
        (fun u hu => (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 (by linarith [hu.1]) (by linarith [hu.2]) hn).1.2)
        ⟨u₀, hu₀, hlt1⟩
      rw [← lemma2_localBkm_eq_integral A B hq0 hq1, intervalIntegral.integral_const,
        smul_eq_mul, mul_one, sub_zero] at hint_lt
      linarith
    have hgn_ge1 : ∀ u ∈ Icc (0 : ℝ) 1, 1 ≤ binaryMixG (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1 u := by
      intro u hu
      have h := (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2 hn).2
      rw [hg_eq1 u hu] at h
      have hfn1 : scalarRepetition n 1 = 1 := by
        unfold scalarRepetition
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        field_simp [hn_pos.ne']; ring
      rwa [hfn1] at h
    have hgn_cont : ContinuousOn (binaryMixG (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1) (Icc 0 1) :=
      binaryMixG_continuousOn (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1
    have han_ge1 : 1 ≤ an := by
      dsimp only [an]
      rw [lemma2_localBkm_eq_integral]
      have hle := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
        (hgn_cont.intervalIntegrable_of_Icc zero_le_one) hgn_ge1
      simpa using hle
    have hfn1 : scalarRepetition n 1 = 1 := by
      unfold scalarRepetition
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      field_simp [hn_pos.ne']; ring
    change curvatureF (scalarRepetition n (curvatureFInv a)) ≤ an
    rw [show a = 1 from ha1, curvatureFInv_one, hfn1, curvatureF_one]
    exact han_ge1
  -- Interior case `0 < a < 1`: apply `spectral_pair_eq_rKernel`, `mixture_hasDerivAt_and_le`, `single_crossing_integral_comparison`.
  let Sr := (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
  have hSr := pairCorestrictMix_posDef A B hq0 hq1
  let U := hermEigUnitary hSr.isHermitian
  let lam := hSr.isHermitian.eigenvalues
  let Hr : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    (Real.sqrt (q * (1 - q)) : ℂ) • ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat)
  let Heig := Uᴴ * Hr * U
  have hHr_herm : Hr.IsHermitian := by
    have hdiff := (pairCorestrictA A B).posSemidef.isHermitian.sub (pairCorestrictB A B).posSemidef.isHermitian
    ext i j
    simp only [Hr, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have := congrFun (congrFun hdiff.eq i) j
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using
      congrArg ((Real.sqrt (q * (1 - q)) : ℂ) * ·) this
  have hHeig_herm : Heig.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hHr_herm.eq, ← Matrix.mul_assoc]
  -- Write `g(u) = ∑ p : Fin r × Fin r, w_p * binaryCurvature (s_p) u` on `[0, 1)`.
  let wp : Fin (pairSuppRank A B) × Fin (pairSuppRank A B) → ℝ := fun p =>
    (Complex.normSq (Heig p.1 p.2) / 2) * ((lam p.1)⁻¹ + (lam p.2)⁻¹)
  let sp : Fin (pairSuppRank A B) × Fin (pairSuppRank A B) → ℝ := fun p =>
    4 * lam p.1 * lam p.2 / (lam p.1 + lam p.2) ^ 2
  have hwp_nn : ∀ p, 0 ≤ wp p := fun p =>
    mul_nonneg (div_nonneg (Complex.normSq_nonneg _) zero_le_two)
      (add_nonneg (inv_nonneg.mpr (hSr.eigenvalues_pos p.1).le) (inv_nonneg.mpr (hSr.eigenvalues_pos p.2).le))
  have hsp_pos : ∀ p, 0 < sp p := fun p =>
    div_pos (by positivity [hSr.eigenvalues_pos p.1, hSr.eigenvalues_pos p.2])
      (sq_pos_of_pos (add_pos (hSr.eigenvalues_pos p.1) (hSr.eigenvalues_pos p.2)))
  have hsp_le1 : ∀ p, sp p ≤ 1 := fun p => by
    rw [div_le_one (sq_pos_of_pos (add_pos (hSr.eigenvalues_pos p.1) (hSr.eigenvalues_pos p.2)))]
    nlinarith [sq_nonneg (lam p.1 - lam p.2)]
  have hg_mix : ∀ u ∈ Ico (0 : ℝ) 1,
      binaryMixG A B hq0 hq1 u = ∑ p : Fin (pairSuppRank A B) × Fin (pairSuppRank A B), wp p * binaryCurvature (sp p) u := by
    intro u hu
    rw [Fintype.sum_prod_type]
    have hsymm : ∀ i j, Complex.normSq (Heig j i) = Complex.normSq (Heig i j) := fun i j => by
      have h := congrFun (congrFun hHeig_herm.eq i) j
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      rw [← h, Complex.normSq_conj]
    have hswap : ∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam j + (1 - u) * lam i)) =
        ∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]
    have h1 : binaryMixG A B hq0 hq1 u =
        ∑ i, ∑ j, (Complex.normSq (Heig i j) / 2) *
          (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i)) := by
      have hsum : (∑ i, ∑ j, (Complex.normSq (Heig i j) / 2) *
            (2 / ((1 + u) * lam i + (1 - u) * lam j) + 2 / ((1 + u) * lam j + (1 - u) * lam i))) =
          (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j))) +
          (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam j + (1 - u) * lam i))) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hswap]
      change ∑ i, ∑ j, Complex.normSq (Heig i j) * (2 / ((1 + u) * lam i + (1 - u) * lam j)) = _
      ring
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [spectral_pair_eq_rKernel (hSr.eigenvalues_pos i) (hSr.eigenvalues_pos j) hu.1 hu.2]
    dsimp only [wp, sp]; ring
  have hwp_sum_le1 : ∑ p : Fin (pairSuppRank A B) × Fin (pairSuppRank A B), wp p ≤ 1 := by
    have hg1 := (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 zero_le_one le_rfl hn).1.2
    have hsum_eq : ∑ p : Fin (pairSuppRank A B) × Fin (pairSuppRank A B), wp p = binaryMixG A B hq0 hq1 1 := by
      rw [Fintype.sum_prod_type]
      have hsymm : ∀ i j, Complex.normSq (Heig j i) = Complex.normSq (Heig i j) := fun i j => by
        have h := congrFun (congrFun hHeig_herm.eq i) j
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
        rw [← h, Complex.normSq_conj]
      have hswap : ∑ i, ∑ j, Complex.normSq (Heig i j) * (lam j)⁻¹ =
          ∑ i, ∑ j, Complex.normSq (Heig i j) * (lam i)⁻¹ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]
      have h1 : ∑ i, ∑ j, wp (i, j) =
          (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (lam i)⁻¹) +
          (1 / 2) * (∑ i, ∑ j, Complex.normSq (Heig i j) * (lam j)⁻¹) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp only [wp]; ring
      rw [h1, hswap]
      unfold binaryMixG
      have h2 : ∀ i j, 2 / ((1 + (1 : ℝ)) * hSr.isHermitian.eigenvalues i + (1 - 1) * hSr.isHermitian.eigenvalues j) =
          (hSr.isHermitian.eigenvalues i)⁻¹ := fun i j => by
        have hi := (hSr.eigenvalues_pos i).ne'; field_simp [hi]; ring
      simp_rw [h2]; dsimp only [lam]; ring
    linarith
  let g := binaryMixG A B hq0 hq1
  let sStar := curvatureFInv a
  have hsStar_mem : sStar ∈ Icc (0 : ℝ) 1 := curvatureFInv_mem ⟨ha_nn, ha_le1⟩
  have hsStar0 : 0 < sStar := by
    by_contra h0
    have hs0 : sStar = 0 := le_antisymm (not_lt.mp h0) hsStar_mem.1
    have hF := curvatureF_curvatureFInv ⟨ha_nn, ha_le1⟩
    rw [show curvatureFInv a = 0 from hs0, curvatureF_zero] at hF
    linarith
  have hsStar1 : sStar < 1 := by
    by_contra h1
    have hs1 : sStar = 1 := le_antisymm hsStar_mem.2 (not_lt.mp h1)
    have hF := curvatureF_curvatureFInv ⟨ha_nn, ha_le1⟩
    rw [show curvatureFInv a = 1 from hs1, curvatureF_one] at hF
    linarith
  have hg_cont : ContinuousOn g (Icc 0 1) := binaryMixG_continuousOn A B hq0 hq1
  have hg_mono : MonotoneOn g (Icc 0 1) := by
    intro u₁ hu₁ u₂ hu₂ hle
    by_cases hu₂_lt1 : u₂ < 1
    · dsimp only [g]; rw [hg_mix u₁ ⟨hu₁.1, lt_of_le_of_lt hle hu₂_lt1⟩, hg_mix u₂ ⟨hu₂.1, hu₂_lt1⟩]
      refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwp_nn p)
      unfold binaryCurvature
      have hd2 : 0 < 1 - (1 - sp p) * u₂ ^ 2 := by nlinarith [hsp_pos p, hsp_le1 p, hu₂.1, hu₂.2]
      refine div_le_div_of_nonneg_left (hsp_pos p).le hd2 ?_
      have : u₁ ^ 2 ≤ u₂ ^ 2 := by nlinarith [hu₁.1, hu₂.1]
      nlinarith [hsp_le1 p]
    · have hu2_eq : u₂ = 1 := le_antisymm hu₂.2 (not_lt.mp hu₂_lt1)
      subst hu2_eq
      -- By continuity of `g` at `1` from the left:
      have hlim : Tendsto g (𝓝[Ico 0 1] 1) (𝓝 (g 1)) :=
        (hg_cont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ico_subset_Icc_self)
      have hnebot : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
      by_cases hu₁_lt1 : u₁ < 1
      · refine ge_of_tendsto hlim ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hu₁_lt1), self_mem_nhdsWithin] with t ht1 ht2
        dsimp only [g]; rw [hg_mix u₁ ⟨hu₁.1, hu₁_lt1⟩, hg_mix t ht2]
        refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hwp_nn p)
        unfold binaryCurvature
        have hd2 : 0 < 1 - (1 - sp p) * t ^ 2 := by nlinarith [hsp_pos p, hsp_le1 p, ht2.1, ht2.2]
        refine div_le_div_of_nonneg_left (hsp_pos p).le hd2 ?_
        have : u₁ ^ 2 ≤ t ^ 2 := by nlinarith [hu₁.1, ht2.1, show u₁ < t from ht1]
        nlinarith [hsp_le1 p]
      · have hu1_eq : u₁ = 1 := le_antisymm hu₁.2 (not_lt.mp hu₁_lt1)
        rw [hu1_eq]
  have hg_pos : ∀ u ∈ Ico (0 : ℝ) 1, 0 < g u := by
    intro u hu
    dsimp only [g]; rw [hg_mix u hu]
    by_contra hle
    have h0 : ∑ p, wp p * binaryCurvature (sp p) u = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun p _ => mul_nonneg (hwp_nn p)
        (div_nonneg (hsp_pos p).le (by nlinarith [hsp_pos p, hsp_le1 p, hu.1, hu.2])))
    have hwp0 : ∀ p, wp p = 0 := fun p => by
      have hp0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (hwp_nn p)
        (div_nonneg (hsp_pos p).le (by nlinarith [hsp_pos p, hsp_le1 p, hu.1, hu.2]))).mp h0 p (Finset.mem_univ p)
      have hr_pos : 0 < binaryCurvature (sp p) u :=
        div_pos (hsp_pos p) (by nlinarith [hsp_pos p, hsp_le1 p, hu.1, hu.2])
      exact (mul_eq_zero.mp hp0).resolve_right hr_pos.ne'
    have hg0 : ∀ t ∈ Ico (0 : ℝ) 1, g t = 0 := fun t ht => by
      dsimp only [g]; rw [hg_mix t ht]; exact Finset.sum_eq_zero fun p _ => by rw [hwp0 p, zero_mul]
    have ha0' : a = 0 := by
      dsimp only [a]
      rw [lemma2_localBkm_eq_integral A B hq0 hq1]
      have hae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) 1 → g t = 0 := by
        filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬(t ≠ 1)} = 0)] with t ht hmem
        rw [uIoc_of_le zero_le_one] at hmem
        exact hg0 t ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    linarith
  have hg_lt1 : ∀ u ∈ Ico (0 : ℝ) 1, g u < 1 := by
    intro u hu
    by_contra hge
    have hg1 : g u = 1 := le_antisymm (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2.le hn).1.2 (not_lt.mp hge)
    -- If `g u = 1` for `u < 1`, then `∑ wp p * r_{sp p}(u) = 1`, forcing `∑ wp p = 1` and `sp p = 1` whenever `wp p > 0`, so `g ≡ 1` and `a = 1`.
    dsimp only [g] at hg1; rw [hg_mix u hu] at hg1
    have hr_le1 : ∀ p, binaryCurvature (sp p) u ≤ 1 := fun p => by
      unfold binaryCurvature
      rw [div_le_one (by nlinarith [hsp_pos p, hsp_le1 p, hu.1, hu.2])]
      have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      nlinarith [hsp_le1 p]
    have hall1 : ∀ p, wp p > 0 → binaryCurvature (sp p) u = 1 := fun p hwp_pos => by
      by_contra hne
      have hlt : binaryCurvature (sp p) u < 1 := lt_of_le_of_ne (hr_le1 p) hne
      have hsum_lt : ∑ q, wp q * binaryCurvature (sp q) u < ∑ q, wp q :=
        Finset.sum_lt_sum (fun q _ => mul_le_of_le_one_right (hwp_nn q) (hr_le1 q))
          ⟨p, Finset.mem_univ p, by nlinarith⟩
      linarith
    have hsp_eq1 : ∀ p, wp p > 0 → sp p = 1 := fun p hwp_pos => by
      have h1 := hall1 p hwp_pos
      unfold binaryCurvature at h1
      have hden : 0 < 1 - (1 - sp p) * u ^ 2 := by nlinarith [hsp_pos p, hsp_le1 p, hu.1, hu.2]
      rw [div_eq_one_iff_eq hden.ne'] at h1
      have : (1 - sp p) * (1 - u ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h3
      · linarith
      · nlinarith [hu.1, hu.2]
    have hwp_sum1 : ∑ p, wp p = 1 := by
      have h1 : ∑ p, wp p * binaryCurvature (sp p) u ≤ ∑ p, wp p :=
        Finset.sum_le_sum fun p _ => mul_le_of_le_one_right (hwp_nn p) (hr_le1 p)
      linarith
    have hg_eq1 : ∀ t ∈ Ico (0 : ℝ) 1, g t = 1 := fun t ht => by
      dsimp only [g]; rw [hg_mix t ht, ← hwp_sum1]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases eq_or_lt_of_le (hwp_nn p) with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [hsp_eq1 p hpos]; simp [binaryCurvature]
    have ha1' : a = 1 := by
      dsimp only [a]
      rw [lemma2_localBkm_eq_integral A B hq0 hq1]
      have hae : ∀ᵐ t : ℝ ∂volume, t ∈ uIoc (0 : ℝ) 1 → g t = 1 := by
        filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬(t ≠ 1)} = 0)] with t ht hmem
        rw [uIoc_of_le zero_le_one] at hmem
        exact hg_eq1 t ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const]; simp
    linarith
  let g' : ℝ → ℝ := fun u =>
    ∑ p : Fin (pairSuppRank A B) × Fin (pairSuppRank A B),
      wp p * ((2 * u / (1 - u ^ 2)) * binaryCurvature (sp p) u * (1 - binaryCurvature (sp p) u))
  have hg_deriv : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    have hmix := (mixture_hasDerivAt_and_le Finset.univ wp sp (fun p _ => hwp_nn p) hwp_sum_le1
      (fun p _ => (hsp_pos p).le) (fun p _ => hsp_le1 p) hu.1 hu.2).1
    have hagree : ∀ t ∈ Ioo (-1 : ℝ) 1,
        g t = ∑ p, wp p * binaryCurvature (sp p) t := fun t ht => by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact hg_mix t ⟨ht0, ht.2⟩
      · have hg_even : g t = g (-t) := by
          unfold g binaryMixG
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hsym : Complex.normSq (Heig j i) = Complex.normSq (Heig i j) := by
            have h := congrFun (congrFun hHeig_herm.eq i) j
            simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
            rw [← h, Complex.normSq_conj]
          rw [hsym]; congr 1; congr 1; ring
        have hr_even : ∀ s : ℝ, binaryCurvature s t = binaryCurvature s (-t) := fun s => by
          unfold binaryCurvature; ring_nf
        rw [hg_even]; dsimp only [g]; rw [hg_mix (-t) ⟨by linarith, by linarith [ht.1]⟩]
        exact Finset.sum_congr rfl fun p _ => by rw [hr_even]
    exact hmix.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith [hu.1]) hu.2) hagree)
  have hg_ode : ∀ u ∈ Ico (0 : ℝ) 1, g' u ≤ (2 * u / (1 - u ^ 2)) * g u * (1 - g u) := by
    intro u hu
    have h := (mixture_hasDerivAt_and_le Finset.univ wp sp (fun p _ => hwp_nn p) hwp_sum_le1
      (fun p _ => (hsp_pos p).le) (fun p _ => hsp_le1 p) hu.1 hu.2).2
    dsimp only at h
    dsimp only [g, g']
    rwa [← hg_mix u hu] at h
  have hint_eq : ∫ u in (0 : ℝ)..1, g u = curvatureF sStar := by
    rw [← lemma2_localBkm_eq_integral A B hq0 hq1, curvatureF_curvatureFInv ⟨ha_nn, ha_le1⟩]
  have hcmp := single_crossing_integral_comparison hn hsStar0 hsStar1 hg_cont hg_mono hg_pos hg_lt1
    (fun u hu => (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2 hn).1)
    hg_deriv hg_ode hint_eq
  have hfn_cont : ContinuousOn (fun u => scalarRepetition n (g u)) (Icc 0 1) := by
    unfold scalarRepetition
    refine (continuousOn_const.mul hg_cont).div (continuousOn_const.add (continuousOn_const.mul hg_cont)) fun u hu => ?_
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2 hn).1.1
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) h2]
  have hgn_cont : ContinuousOn (binaryMixG (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1) (Icc 0 1) :=
    binaryMixG_continuousOn (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1
  have hint_le : ∫ u in (0 : ℝ)..1, scalarRepetition n (g u) ≤
      ∫ u in (0 : ℝ)..1, binaryMixG (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1 u :=
    intervalIntegral.integral_mono_on zero_le_one (hfn_cont.intervalIntegrable_of_Icc zero_le_one)
      (hgn_cont.intervalIntegrable_of_Icc zero_le_one)
      (fun u hu => (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2 hn).2)
  rw [← lemma2_localBkm_eq_integral] at hint_le
  exact hcmp.trans hint_le

/-! ### 5. Theorem 2(1): Universal Noncommutative Repetition Lower Bound -/

private def vecKronPower {d : ℕ} (φ : Fin d → ℂ) : (m : ℕ) → (Fin (d ^ m) → ℂ)
  | 0 => fun _ => 1
  | m + 1 => fun idx => vecKronPower φ m (finProdFinEquiv.symm idx).1 * φ (finProdFinEquiv.symm idx).2

private lemma vecKronPower_norm {d : ℕ} (φ : Fin d → ℂ) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∀ m : ℕ, ∑ i : Fin (d ^ m), ‖vecKronPower φ m i‖ ^ 2 = 1
  | 0 => by
      simp only [vecKronPower, norm_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        pow_zero, nsmul_eq_mul, Nat.cast_one, mul_one]
  | k + 1 => by
      have hsum : ∑ i : Fin (d ^ (k + 1)), ‖vecKronPower φ (k + 1) i‖ ^ 2 =
          ∑ p : Fin (d ^ k) × Fin d, ‖vecKronPower φ (k + 1) (finProdFinEquiv p)‖ ^ 2 :=
        (Fintype.sum_equiv (finProdFinEquiv (m := d ^ k) (n := d)) _ _ (fun _ => rfl)).symm
      rw [hsum, Fintype.sum_prod_type]
      simp only [vecKronPower, Equiv.symm_apply_apply, norm_mul, mul_pow,
        ← Finset.mul_sum, hφ, mul_one, vecKronPower_norm φ hφ k]

private lemma vecKronPower_orth {d : ℕ} {φ₀ φ₁ : Fin d → ℂ} (horth : ∑ i, star (φ₀ i) * φ₁ i = 0) :
    ∀ m : ℕ, 1 ≤ m → ∑ i : Fin (d ^ m), star (vecKronPower φ₀ m i) * vecKronPower φ₁ m i = 0
  | 0, hm => by omega
  | k + 1, _ => by
      have hsum : ∑ i : Fin (d ^ (k + 1)), star (vecKronPower φ₀ (k + 1) i) * vecKronPower φ₁ (k + 1) i =
          ∑ p : Fin (d ^ k) × Fin d,
            star (vecKronPower φ₀ (k + 1) (finProdFinEquiv p)) * vecKronPower φ₁ (k + 1) (finProdFinEquiv p) :=
        (Fintype.sum_equiv (finProdFinEquiv (m := d ^ k) (n := d)) _ _ (fun _ => rfl)).symm
      rw [hsum, Fintype.sum_prod_type]
      simp only [vecKronPower, Equiv.symm_apply_apply, star_mul']
      have hfac : ∀ a : Fin (d ^ k), ∑ b : Fin d,
          (star (vecKronPower φ₀ k a) * star (φ₀ b)) * (vecKronPower φ₁ k a * φ₁ b) =
          (star (vecKronPower φ₀ k a) * vecKronPower φ₁ k a) * ∑ b : Fin d, star (φ₀ b) * φ₁ b := fun a => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hfac a, horth, mul_zero]

private lemma vecKronPower_pureState {d : ℕ} (φ : Fin d → ℂ) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) :
    ∀ m : ℕ, (pureState (vecKronPower φ m) (vecKronPower_norm φ hφ m)).mat =
      matKronPower (pureState φ hφ).mat m
  | 0 => by
      ext i j
      have hi : i = j := Fin.ext (by
        have h1 : i.val < 1 := by simpa using i.isLt
        have h2 : j.val < 1 := by simpa using j.isLt
        omega)
      subst hi
      change (1 : ℂ) * star (1 : ℂ) = (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) ℂ) i i
      simp [Matrix.one_apply]
  | k + 1 => by
      ext r s
      obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
      change vecKronPower φ (k + 1) (finProdFinEquiv (r₁, r₂)) *
          star (vecKronPower φ (k + 1) (finProdFinEquiv (s₁, s₂))) =
        kronMat (matKronPower (pureState φ hφ).mat k) (pureState φ hφ).mat
          (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (s₁, s₂))
      rw [kronMat_finProdFinEquiv, ← vecKronPower_pureState φ hφ k]
      simp only [pureState, Matrix.of_apply, vecKronPower, Equiv.symm_apply_apply, star_mul']
      ring

private lemma binaryLocal_le_commuting {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁)
    (N : QuantumChannel d₁ d₂)
    (φ₀ φ₁ : Fin d₁ → ℂ) (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
    (horth : ∑ i, star (φ₀ i) * φ₁ i = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    binaryMixLocalBkm (applyDensity N (pureState φ₀ hφ₀)) (applyDensity N (pureState φ₁ hφ₁))
      ht0 ht1 ≤ commutingEtaD umegakiRelEntropy N := by
  let An := applyDensity N (pureState φ₀ hφ₀)
  let Bn := applyDensity N (pureState φ₁ hφ₁)
  have hloc_bdd : BddAbove { s : ℝ | ∃ (t' : ℝ) (ht0' : 0 < t') (ht1' : t' < 1), s = binaryMixLocalBkm An Bn ht0' ht1' } :=
    ⟨1, by rintro s ⟨t', ht0', ht1', rfl⟩; exact binaryMixLocalBkm_le_one An Bn ht0' ht1'⟩
  have h1 : binaryMixLocalBkm An Bn ht0 ht1 ≤
      sSup { r : ℝ | ∃ (p' q' : ℝ) (hp0' : 0 < p') (hp1' : p' < 1) (hq0' : 0 < q') (hq1' : q' < 1),
        p' ≠ q' ∧ r = (umegakiD (mixDensity p' hp0'.le hp1'.le An Bn) (mixDensity q' hq0'.le hq1'.le An Bn)).toReal / bernKl p' q' } := by
    rw [lemma2_sup_div_eq_sup_localBkm An Bn]
    exact le_csSup hloc_bdd ⟨t, ht0, ht1, rfl⟩
  refine le_trans h1 ?_
  rw [quantum_output_binary_reduction hd₁ N]
  refine csSup_le ⟨_, 1 / 4, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩ ?_
  rintro r ⟨p', q', hp0', hp1', hq0', hq1', hne', rfl⟩
  have hNpow_mix : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      applyDensity N
        (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ x hx0 hx1) =
      mixDensity x hx0 hx1 An Bn := fun x hx0 hx1 => by
    refine densityMatrix_ext ?_
    have hlin : N.applyMat
        ((x : ℂ) • (pureState φ₀ hφ₀).mat +
         ((1 - x : ℝ) : ℂ) • (pureState φ₁ hφ₁).mat) =
        (x : ℂ) • N.applyMat (pureState φ₀ hφ₀).mat +
        ((1 - x : ℝ) : ℂ) • N.applyMat (pureState φ₁ hφ₁).mat := by
      simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
    change N.applyMat _ = _
    rw [binaryPureMix, mixDensity, hlin]
    rfl
  have hmem := le_csSup (binaryEtaD_bddAbove N)
    ⟨φ₀, φ₁, hφ₀, hφ₁, horth,
      p', q', hp0', hp1', hq0', hq1', hne', rfl⟩
  rwa [hNpow_mix p' hp0'.le hp1'.le, hNpow_mix q' hq0'.le hq1'.le] at hmem

private lemma binaryLocal_power_le_commuting {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁)
    (N : QuantumChannel d₁ d₂)
    (φ₀ φ₁ : Fin d₁ → ℂ) (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
    (horth : ∑ i, star (φ₀ i) * φ₁ i = 0) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    binaryMixLocalBkm (matKronPowerDensity (applyDensity N (pureState φ₀ hφ₀)) n)
      (matKronPowerDensity (applyDensity N (pureState φ₁ hφ₁)) n) ht0 ht1 ≤
      commutingEtaD umegakiRelEntropy (channelPower N n) := by
  have hd1n : 2 ≤ d₁ ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ d₁ ^ 1 := Nat.pow_le_pow_left hd₁ 1
      _ ≤ d₁ ^ n := Nat.pow_le_pow_right (by omega) hn
  let vecPow := @vecKronPower d₁
  have hvec_norm : ∀ (φ : Fin d₁ → ℂ), (∑ i, ‖φ i‖ ^ 2 = 1) → ∀ m : ℕ, ∑ i : Fin (d₁ ^ m), ‖vecPow φ m i‖ ^ 2 = 1 :=
    fun φ hφ m => vecKronPower_norm φ hφ m
  have hvec_orth : ∀ m : ℕ, 1 ≤ m → ∑ i : Fin (d₁ ^ m), star (vecPow φ₀ m i) * vecPow φ₁ m i = 0 :=
    fun m hm => vecKronPower_orth horth m hm
  have hvec_pure : ∀ (φ : Fin d₁ → ℂ) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (m : ℕ),
      (pureState (vecPow φ m) (hvec_norm φ hφ m)).mat = matKronPower (pureState φ hφ).mat m :=
    fun φ hφ m => vecKronPower_pureState φ hφ m
  have hNpow_pure : ∀ (φ : Fin d₁ → ℂ) (hφ : ∑ i, ‖φ i‖ ^ 2 = 1),
      applyDensity (channelPower N n) (pureState (vecPow φ n) (hvec_norm φ hφ n)) =
        matKronPowerDensity (applyDensity N (pureState φ hφ)) n := by
    intro φ hφ
    refine densityMatrix_ext ?_
    change (channelPower N n).applyMat (pureState (vecPow φ n) (hvec_norm φ hφ n)).mat = _
    rw [hvec_pure φ hφ n, channelPower_applyMat_kronPower, matKronPowerDensity_mat]
    rfl
  rw [← hNpow_pure φ₀ hφ₀, ← hNpow_pure φ₁ hφ₁]
  exact binaryLocal_le_commuting hd1n _ _ _ _ _ (hvec_orth n hn) ht0 ht1

/-- Binary local coefficients with an optional restriction on the two outputs. -/
def binaryLocalRatios {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (P : DensityMatrix d₂ → DensityMatrix d₂ → Prop) : Set ℝ :=
  {r | ∃ (φ₀ φ₁ : Fin d₁ → ℂ) (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
      (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1),
    (∑ i, star (φ₀ i) * φ₁ i = 0) ∧
    P (applyDensity N (pureState φ₀ hφ₀)) (applyDensity N (pureState φ₁ hφ₁)) ∧
    r = binaryMixLocalBkm (applyDensity N (pureState φ₀ hφ₀))
      (applyDensity N (pureState φ₁ hφ₁)) ht0 ht1}

lemma binaryLocalRatios_le {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂)
    (P : DensityMatrix d₂ → DensityMatrix d₂ → Prop) :
    sSup (binaryLocalRatios N P) ≤ commutingEtaD umegakiRelEntropy N := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨a,b,ha,hb,_,h₀,h₁,hab,_,rfl⟩
    exact binaryLocal_le_commuting hd₁ N a b ha hb hab h₀ h₁
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma binaryLocalRatios_eq_of_all {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂)
    (P : DensityMatrix d₂ → DensityMatrix d₂ → Prop)
    (hall : ∀ ρ σ, P (applyDensity N ρ) (applyDensity N σ)) :
    sSup (binaryLocalRatios N P) = commutingEtaD umegakiRelEntropy N := by
  refine le_antisymm (binaryLocalRatios_le hd₁ N P) ?_
  rw [quantum_output_binary_reduction hd₁ N]
  refine csSup_le (binaryEtaD_set_nonempty hd₁ N) ?_
  rintro _ ⟨φ₀,φ₁,hφ₀,hφ₁,horth,p,q,hp0,hp1,hq0,hq1,hne,rfl⟩
  let A := applyDensity N (pureState φ₀ hφ₀)
  let B := applyDensity N (pureState φ₁ hφ₁)
  have hNmix : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1),
      applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ x hx0 hx1) = mixDensity x hx0 hx1 A B := fun x hx0 hx1 => by
    refine densityMatrix_ext ?_
    change N.applyMat ((x : ℂ) • (pureState φ₀ hφ₀).mat + ((1 - x : ℝ) : ℂ) • (pureState φ₁ hφ₁).mat) =
      (x : ℂ) • N.applyMat (pureState φ₀ hφ₀).mat + ((1 - x : ℝ) : ℂ) • N.applyMat (pureState φ₁ hφ₁).mat
    simp only [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hNmix p hp0.le hp1.le, hNmix q hq0.le hq1.le]
  -- By Lemma 2(2), the ratio is `≤ sup_{t ∈ (0, 1)} binaryMixLocalBkm A B t`.
  set S_loc := { s : ℝ | ∃ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1), s = binaryMixLocalBkm A B ht0 ht1 }
  have hS_loc_ne : S_loc.Nonempty := ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩
  have hratio_le_loc : (umegakiD (mixDensity p hp0.le hp1.le A B) (mixDensity q hq0.le hq1.le A B)).toReal /
      bernKl p q ≤ sSup S_loc := by
    rw [← lemma2_sup_div_eq_sup_localBkm A B]
    have hdiv_bdd : BddAbove { r : ℝ | ∃ (p' q' : ℝ) (hp0' : 0 < p') (hp1' : p' < 1) (hq0' : 0 < q') (hq1' : q' < 1),
        p' ≠ q' ∧ r = (umegakiD (mixDensity p' hp0'.le hp1'.le A B) (mixDensity q' hq0'.le hq1'.le A B)).toReal / bernKl p' q' } := by
      refine ⟨1, ?_⟩
      rintro r ⟨p', q', hp0', hp1', hq0', hq1', hne', rfl⟩
      have hD := umegakiD_binaryPureMix φ₀ φ₁ hφ₀ hφ₁ horth hp0'.le hp1'.le hq0' hq1'
      have hbk := bernKl_pos hp0'.le hp1'.le hq0' hq1' hne'
      have hle := etaD_ratio_le_one umegakiRelEntropy N
        (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p' hp0'.le hp1'.le)
        (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q' hq0'.le hq1'.le)
        (by change 0 < umegakiD _ _; rw [hD]; exact ENNReal.ofReal_pos.mpr hbk)
        (by change umegakiD _ _ < ⊤; rw [hD]; exact ENNReal.ofReal_lt_top)
      rw [hNmix p' hp0'.le hp1'.le, hNmix q' hq0'.le hq1'.le] at hle
      have hden : (umegakiRelEntropy.D (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p' hp0'.le hp1'.le)
          (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q' hq0'.le hq1'.le)).toReal = bernKl p' q' := by
        change (umegakiD _ _).toReal = _; rw [hD, ENNReal.toReal_ofReal hbk.le]
      rwa [hden] at hle
    exact le_csSup hdiv_bdd ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
  refine hratio_le_loc.trans (csSup_le hS_loc_ne ?_)
  rintro _ ⟨t,h₀,h₁,rfl⟩
  refine le_csSup (s := binaryLocalRatios N P) ⟨1, ?_⟩
    ⟨φ₀,φ₁,hφ₀,hφ₁,t,h₀,h₁,horth,hall _ _,rfl⟩
  rintro _ ⟨_,_,_,_,_,h₀',h₁',_,_,rfl⟩
  exact binaryMixLocalBkm_le_one _ _ h₀' h₁'

private lemma binary_repetition_transfer {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁)
    (N : QuantumChannel d₁ d₂) {n : ℕ} (hn : 1 ≤ n)
    (P : DensityMatrix d₂ → DensityMatrix d₂ → Prop)
    (he : sSup (binaryLocalRatios N P) = commutingEtaD umegakiRelEntropy N)
    (T : ℝ → ℝ) (ht : ContinuousOn T (Icc 0 1)) (hz : T 0 = 0)
    (hb : ∀ (A B : DensityMatrix d₂), P A B → ∀ (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1),
      T (binaryMixLocalBkm A B h₀ h₁) ≤
        binaryMixLocalBkm (matKronPowerDensity A n) (matKronPowerDensity B n) h₀ h₁) :
    T (commutingEtaD umegakiRelEntropy N) ≤ commutingEtaD umegakiRelEntropy (channelPower N n) := by
  rw [← he]
  by_cases hs : (binaryLocalRatios N P).Nonempty
  · have hm : binaryLocalRatios N P ⊆ Icc (0 : ℝ) 1 := by
      rintro _ ⟨_,_,_,_,_,h₀,h₁,_,_,rfl⟩
      exact ⟨binaryMixLocalBkm_nonneg _ _ h₀ h₁, binaryMixLocalBkm_le_one _ _ h₀ h₁⟩
    have hu : BddAbove (binaryLocalRatios N P) := ⟨1, fun _ h => (hm h).2⟩
    have hc := csSup_mem_closure hs hu
    exact closure_minimal (t := Icc (0 : ℝ) 1 ∩
      {r | T r ≤ commutingEtaD umegakiRelEntropy (channelPower N n)})
      (fun r hr => ⟨hm hr, by
        rcases hr with ⟨a,b,ha,hb₂,q,h₀,h₁,hab,hp,rfl⟩
        exact (hb _ _ hp q h₀ h₁).trans
          (binaryLocal_power_le_commuting hd₁ N a b ha hb₂ hab h₀ h₁ hn)⟩)
      (ht.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) hc |>.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Real.sSup_empty, hz]
    refine Real.sSup_nonneg ?_
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Theorem 2(1) (eq. (8)):** For every finite-dimensional quantum channel `N` with `d₁ ≥ 2`
and every `n ≥ 1`,
`η_D(N^{⊗ n}) ≥ c(N^{⊗ n}) ≥ F(f_n(F⁻¹(c(N))))`. -/
theorem theorem2_universal_repetition_lb {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁)
    (N : QuantumChannel d₁ d₂) {n : ℕ} (hn : 1 ≤ n) :
    curvatureF (scalarRepetition n (curvatureFInv (commutingEtaD umegakiRelEntropy N))) ≤
      commutingEtaD umegakiRelEntropy (channelPower N n) ∧
    commutingEtaD umegakiRelEntropy (channelPower N n) ≤
      etaD umegakiRelEntropy (channelPower N n) := by
  have hd1n : 2 ≤ d₁ ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ d₁ ^ 1 := Nat.pow_le_pow_left hd₁ 1
      _ ≤ d₁ ^ n := Nat.pow_le_pow_right (by omega) hn
  have hpart2 : commutingEtaD umegakiRelEntropy (channelPower N n) ≤
      etaD umegakiRelEntropy (channelPower N n) :=
    commutingEtaD_le_etaD umegakiRelEntropy (channelPower N n)
      (commutingEtaD_set_nonempty hd1n (channelPower N n))
  refine ⟨?_, hpart2⟩
  have hT_cont : ContinuousOn (fun x => curvatureF (scalarRepetition n (curvatureFInv x))) (Icc 0 1) := by
    have hfn_cont : ContinuousOn (scalarRepetition n) (Icc 0 1) := by
      unfold scalarRepetition
      refine (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun s hs => ?_
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      change 1 + ((n : ℝ) - 1) * s ≠ 0
      linarith [mul_nonneg hn1 hs.1]
    have hfn_maps : MapsTo (scalarRepetition n) (Icc 0 1) (Icc 0 1) := fun s hs => by
      unfold scalarRepetition
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hd : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith [hs.1]
      exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n) hs.1) hd.le, (div_le_one hd).mpr (by nlinarith [hs.2])⟩
    exact (curvatureF_continuousOn.comp hfn_cont hfn_maps).comp curvatureFInv_continuousOn
      (fun y hy => curvatureFInv_mem hy)
  refine binary_repetition_transfer hd₁ N hn (fun _ _ => True)
    (binaryLocalRatios_eq_of_all hd₁ N _ (fun _ _ => trivial)) _ hT_cont ?_
    (fun A B _ _ ht₀ ht₁ => binaryMixLocalBkm_kronPower_ge A B ht₀ ht₁ hn)
  simp [scalarRepetition, curvatureFInv_zero, curvatureF_zero]

/-- **Theorem 2(1) commuting-output strengthening:** When `A` and `B` commute (`A * B = B * A`),
`binaryMixG A B q u` is constant in `u` (equal to `binaryMixLocalBkm A B q`), so
`binaryMixLocalBkm (A^{⊗ n}) (B^{⊗ n}) q ≥ f_n(binaryMixLocalBkm A B q)`. -/
theorem binaryMixLocalBkm_kronPower_ge_of_comm {d : ℕ} (A B : DensityMatrix d)
    (hcomm : A.mat * B.mat = B.mat * A.mat)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 1 ≤ n) :
    scalarRepetition n (binaryMixLocalBkm A B hq0 hq1) ≤
      binaryMixLocalBkm (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1 := by
  -- When `A` and `B` commute, `g(u)` is constant in `u`, so `g(u) = ∫_0^1 g = a(q)`.
  have hg_const : ∀ u ∈ Icc (0 : ℝ) 1,
      binaryMixG A B hq0 hq1 u = binaryMixLocalBkm A B hq0 hq1 := by
    let Ar := pairCorestrictA A B
    let Br := pairCorestrictB A B
    let V := pairSuppIso A B
    have hV_l : Vᴴ * V = 1 := pairSuppIso_mul_self A B
    have hPA : (V * Vᴴ) * A.mat * (V * Vᴴ) = A.mat := (pairSuppIso_proj_eq A B).1
    have hPB : (V * Vᴴ) * B.mat * (V * Vᴴ) = B.mat := (pairSuppIso_proj_eq A B).2
    have hP_idem : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
      calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * Vᴴ := by rw [hV_l, Matrix.mul_one]
    have hAP : A.mat * (V * Vᴴ) = A.mat := by
      calc A.mat * (V * Vᴴ) = ((V * Vᴴ) * A.mat * (V * Vᴴ)) * (V * Vᴴ) := by rw [hPA]
        _ = (V * Vᴴ) * A.mat * ((V * Vᴴ) * (V * Vᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (V * Vᴴ) * A.mat * (V * Vᴴ) := by rw [hP_idem]
        _ = A.mat := hPA
    have hBP : B.mat * (V * Vᴴ) = B.mat := by
      calc B.mat * (V * Vᴴ) = ((V * Vᴴ) * B.mat * (V * Vᴴ)) * (V * Vᴴ) := by rw [hPB]
        _ = (V * Vᴴ) * B.mat * ((V * Vᴴ) * (V * Vᴴ)) := by simp only [Matrix.mul_assoc]
        _ = (V * Vᴴ) * B.mat * (V * Vᴴ) := by rw [hP_idem]
        _ = B.mat := hPB
    have hcomm_r : Ar.mat * Br.mat = Br.mat * Ar.mat := by
      dsimp [Ar, Br, pairCorestrictA, pairCorestrictB, V]
      calc Vᴴ * A.mat * V * (Vᴴ * B.mat * V)
          = Vᴴ * (A.mat * (V * Vᴴ)) * B.mat * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (A.mat * B.mat) * V := by rw [hAP]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * (B.mat * A.mat) * V := by rw [hcomm]
        _ = Vᴴ * (B.mat * (V * Vᴴ)) * A.mat * V := by rw [hBP]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * B.mat * V * (Vᴴ * A.mat * V) := by simp only [Matrix.mul_assoc]
    -- `Sq = q Ar + (1-q) Br` and `H = Ar - Br` commute, so in `Sq`'s eigenbasis `K = Uᴴ H U` is diagonal on distinct eigenvalues:
    let Sq := mixDensity q hq0.le hq1.le Ar Br
    have hSq := pairCorestrictMix_posDef A B hq0 hq1
    let H := Ar.mat - Br.mat
    have hSH_comm : Sq.mat * H = H * Sq.mat := by
      simp only [Sq, mixDensity, H, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, hcomm_r]
      abel
    let U := hermEigUnitary hSq.isHermitian
    let ev := hSq.isHermitian.eigenvalues
    let K := Uᴴ * H * U
    have hK_comm : Matrix.diagonal (fun i => (ev i : ℂ)) * K = K * Matrix.diagonal (fun i => (ev i : ℂ)) := by
      have h1 : Matrix.diagonal (fun i => (ev i : ℂ)) = Uᴴ * Sq.mat * U := by
        rw [hermEig_spectral hSq.isHermitian]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
      rw [h1]
      calc Uᴴ * Sq.mat * U * (Uᴴ * H * U) = Uᴴ * Sq.mat * (U * Uᴴ) * H * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (Sq.mat * H) * U := by rw [hermEigUnitary_self_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Uᴴ * (H * Sq.mat) * U := by rw [hSH_comm]
        _ = Uᴴ * H * (U * Uᴴ) * Sq.mat * U := by rw [hermEigUnitary_self_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = K * (Uᴴ * Sq.mat * U) := by simp only [K, Matrix.mul_assoc]
    have hK_off : ∀ i j, ev i ≠ ev j → K i j = 0 := fun i j hne => by
      have h := congrFun (congrFun hK_comm i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      have hdiff : ((ev i : ℂ) - (ev j : ℂ)) * K i j = 0 := by linear_combination h
      have hneC : (ev i : ℂ) - (ev j : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
      exact (mul_eq_zero.mp hdiff).resolve_left hneC
    have h_indep_all : ∀ t : ℝ, binaryMixG A B hq0 hq1 t = binaryMixG A B hq0 hq1 0 := fun t => by
      unfold binaryMixG
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hev : ev i = ev j
      · have hev' : hSq.isHermitian.eigenvalues i = hSq.isHermitian.eigenvalues j := hev
        rw [hev']; ring
      · have h0 : K i j = 0 := hK_off i j hev
        have hsc0 : (Uᴴ * ((Real.sqrt (q * (1 - q)) : ℂ) • H) * U) i j = 0 := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
          change (Real.sqrt (q * (1 - q)) : ℂ) * K i j = 0
          rw [h0, mul_zero]
        change Complex.normSq ((Uᴴ * ((Real.sqrt (q * (1 - q)) : ℂ) • H) * U) i j) * _ =
          Complex.normSq ((Uᴴ * ((Real.sqrt (q * (1 - q)) : ℂ) • H) * U) i j) * _
        rw [hsc0, map_zero, zero_mul, zero_mul]
    intro u _
    rw [lemma2_localBkm_eq_integral A B hq0 hq1]
    have hconst_int : ∫ t in (0 : ℝ)..1, binaryMixG A B hq0 hq1 t = binaryMixG A B hq0 hq1 0 := by
      have hcongr : Set.EqOn (binaryMixG A B hq0 hq1) (fun _ => binaryMixG A B hq0 hq1 0) (uIcc 0 1) :=
        fun t _ => h_indep_all t
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
    rw [hconst_int, h_indep_all u]
  rw [lemma2_localBkm_eq_integral (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1]
  have hconst : scalarRepetition n (binaryMixLocalBkm A B hq0 hq1) =
      ∫ u in (0 : ℝ)..1, scalarRepetition n (binaryMixG A B hq0 hq1 u) := by
    have hcongr : Set.EqOn (fun u => scalarRepetition n (binaryMixG A B hq0 hq1 u))
        (fun _ => scalarRepetition n (binaryMixLocalBkm A B hq0 hq1)) (uIcc 0 1) := by
      intro u hu; rw [uIcc_of_le zero_le_one] at hu; dsimp only; rw [hg_const u hu]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
  rw [hconst]
  refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun u hu =>
    (binaryMixG_bounds_and_kronPower_ge A B hq0 hq1 hu.1 hu.2 hn).2
  · have hcongr : Set.EqOn (fun u => scalarRepetition n (binaryMixG A B hq0 hq1 u))
        (fun _ => scalarRepetition n (binaryMixLocalBkm A B hq0 hq1)) (uIcc 0 1) := by
      intro u hu; rw [uIcc_of_le zero_le_one] at hu; dsimp only; rw [hg_const u hu]
    exact intervalIntegrable_const.congr (hcongr.symm.mono Set.uIoc_subset_uIcc)
  · exact (binaryMixG_continuousOn (matKronPowerDensity A n) (matKronPowerDensity B n) hq0 hq1).intervalIntegrable_of_Icc zero_le_one

/-- **Theorem 2(1) strict growth:** Whenever `c(N) = η_D(N) ∈ (0, 1)` and `n ≥ 2`,
`η_D(N) < η_D(N^{⊗ n})`. -/
theorem theorem2_strict_growth {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂)
    (heq : commutingEtaD umegakiRelEntropy N = etaD umegakiRelEntropy N)
    (hpos : 0 < etaD umegakiRelEntropy N) (hlt1 : etaD umegakiRelEntropy N < 1)
    {n : ℕ} (hn : 2 ≤ n) :
    etaD umegakiRelEntropy N < etaD umegakiRelEntropy (channelPower N n) := by
  have hlb := theorem2_universal_repetition_lb hd₁ N (by omega : 1 ≤ n)
  have hmem : etaD umegakiRelEntropy N ∈ Icc (0 : ℝ) 1 := ⟨hpos.le, hlt1.le⟩
  let s := curvatureFInv (etaD umegakiRelEntropy N)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := curvatureFInv_mem hmem
  have hs0 : 0 < s := by
    by_contra h0
    have hs0' : s = 0 := le_antisymm (not_lt.mp h0) hs_mem.1
    have hF := curvatureF_curvatureFInv hmem
    rw [show curvatureFInv (etaD umegakiRelEntropy N) = 0 from hs0', curvatureF_zero] at hF
    linarith
  have hs1 : s < 1 := by
    by_contra h1
    have hs1' : s = 1 := le_antisymm hs_mem.2 (not_lt.mp h1)
    have hF := curvatureF_curvatureFInv hmem
    rw [show curvatureFInv (etaD umegakiRelEntropy N) = 1 from hs1', curvatureF_one] at hF
    linarith
  have hfn_gt : s < scalarRepetition n s := by
    unfold scalarRepetition
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
    rw [lt_div_iff₀ hd]; nlinarith [mul_pos hs0 (sub_pos.mpr hs1)]
  have hfn_le1 : scalarRepetition n s ≤ 1 := by
    unfold scalarRepetition
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hd : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
    rw [div_le_one hd]; nlinarith
  have hF_gt : etaD umegakiRelEntropy N < curvatureF (scalarRepetition n s) := by
    have h := curvatureF_strictMonoOn hs_mem ⟨(hs0.trans hfn_gt).le, hfn_le1⟩ hfn_gt
    rwa [curvatureF_curvatureFInv hmem] at h
  rw [heq] at hlb
  exact lt_of_lt_of_le hF_gt (hlb.1.trans hlb.2)

/-- **Theorem 2(1) limit:** Whenever `c(N) = η_D(N) ∈ (0, 1)`,
`lim_{n → ∞} η_D(N^{⊗ n}) = 1`. -/
theorem theorem2_tendsto_one {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (N : QuantumChannel d₁ d₂)
    (heq : commutingEtaD umegakiRelEntropy N = etaD umegakiRelEntropy N)
    (hpos : 0 < etaD umegakiRelEntropy N) (hlt1 : etaD umegakiRelEntropy N < 1) :
    Tendsto (fun n => etaD umegakiRelEntropy (channelPower N n)) atTop (𝓝 1) := by
  let s := curvatureFInv (etaD umegakiRelEntropy N)
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := curvatureFInv_mem ⟨hpos.le, hlt1.le⟩
  have hs0 : 0 < s := by
    by_contra h0
    have hs0' : s = 0 := le_antisymm (not_lt.mp h0) hs_mem.1
    have hF := curvatureF_curvatureFInv ⟨hpos.le, hlt1.le⟩
    rw [show curvatureFInv (etaD umegakiRelEntropy N) = 0 from hs0', curvatureF_zero] at hF
    linarith
  have hfn_lim : Tendsto (fun n : ℕ => scalarRepetition n s) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 - s) / ((n : ℝ) * s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hs0)
    have h1 : Tendsto (fun n : ℕ => 1 / (1 + (1 - s) / ((n : ℝ) * s))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
    rw [add_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    unfold scalarRepetition
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd : 1 + ((n : ℝ) - 1) * s ≠ 0 := by nlinarith [hs_mem.1]
    have hd' : (n : ℝ) * s + (1 - s) ≠ 0 := by linarith [show 0 < 1 + ((n : ℝ) - 1) * s by nlinarith [hs_mem.1]]
    rw [show 1 + (1 - s) / ((n : ℝ) * s) = ((n : ℝ) * s + (1 - s)) / ((n : ℝ) * s) by
      field_simp [hn_pos.ne', hs0.ne']]
    field_simp [hn_pos.ne', hs0.ne', hd, hd']
    ring
  have hF_lim : Tendsto (fun n : ℕ => curvatureF (scalarRepetition n s)) atTop (𝓝 1) := by
    rw [← curvatureF_one]
    have hcont : ContinuousWithinAt curvatureF (Icc 0 1) 1 := curvatureF_continuousOn 1 ⟨zero_le_one, le_rfl⟩
    refine hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hfn_lim ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    unfold scalarRepetition
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hd : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith [hs_mem.1]
    exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg n) hs_mem.1) hd.le, (div_le_one hd).mpr (by nlinarith [hs_mem.2])⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hF_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hlb := theorem2_universal_repetition_lb hd₁ N hn
    rw [heq] at hlb
    exact hlb.1.trans hlb.2
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hd1n : 2 ≤ d₁ ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ d₁ ^ 1 := Nat.pow_le_pow_left hd₁ 1
        _ ≤ d₁ ^ n := Nat.pow_le_pow_right (by omega) hn
    exact etaD_le_one umegakiRelEntropy (channelPower N n) (etaD_set_nonempty hd1n (channelPower N n))

/-- Theorem 2(1), including nonattained suprema over commuting-output pairs. -/
theorem theorem2_commuting_output_lb {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁)
    (N : QuantumChannel d₁ d₂) {n : ℕ} (hn : 1 ≤ n)
    (he : sSup (binaryLocalRatios N (fun A B => A.mat * B.mat = B.mat * A.mat)) =
      commutingEtaD umegakiRelEntropy N) :
    scalarRepetition n (commutingEtaD umegakiRelEntropy N) ≤
      etaD umegakiRelEntropy (channelPower N n) := by
  refine le_trans (binary_repetition_transfer hd₁ N hn _ he (scalarRepetition n) ?_
    (by simp [scalarRepetition])
    (fun A B h _ ht₀ ht₁ => binaryMixLocalBkm_kronPower_ge_of_comm A B h ht₀ ht₁ hn))
    (theorem2_universal_repetition_lb hd₁ N hn).2
  unfold scalarRepetition
  refine (continuousOn_const.mul continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun s hs => ?_
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  change 1 + ((n : ℝ) - 1) * s ≠ 0
  linarith [mul_nonneg (sub_nonneg.mpr h1n) hs.1]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
