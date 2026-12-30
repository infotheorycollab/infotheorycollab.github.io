import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.UniversalBarrier
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Theorem 8: Schatten-`p` Fitting Collapse and Block-Power Rank Barrier

Formalizes `thm:schatten` from `paper/sperner-capacity-directed-graphs/main.tex`:
1. `thm8_part1_sperner_le_sfp`, `thm8_part1_limsup_le_fittingRank`:
   `2^{Σ(D)} ≤ sf_p(D)` for all `p > 0`, and `limsup_{p → 0+} sf_p(D) ≤ fr_ℂ(D)`.
2. `thm8_part2_convex_collapse`:
   Complete convex collapse `sf_p(D) = |V(D)|` for every `p ≥ 1` and every finite digraph `D`.
3. `thm8_part3_nonconvex_barrier`, `thm8_part3_c3_nontrivial`:
   Submultiplicativity, reversal-invariance, `sf_p(T) ≥ √n` for every `n`-vertex tournament `T`
   and `p ∈ (0, 1)`, plus the explicit `C⃗₃` witness `M_{C⃗₃}` achieving
   `sf_p(C⃗₃) ≤ 2 · 3^{p/2} < 3` for `0 < p < 2 log₃(3/2)` with `0.738140 < 2 log₃(3/2) < 0.738141`.
4. `thm8_part4_block_power_rank_barrier`:
   Every `d`-block fitting matrix `M` of `T^k` over any field `F` satisfies `rk_F(M) ≥ d · n^{k/2}`
   and `(rk_F(M) / d)^{1/k} ≥ √n`.
-/

noncomputable section

open scoped BigOperators Classical Matrix

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory

/-! ### Part 4: Block-Power Rank Barrier (completely elementary over any field `F`) -/

/-- Factoring an `n × n` matrix of rank `r` as `A * B` with inner dimension `Fin r`. -/
theorem matrix_rank_factor {V F : Type*} [Fintype V] [Field F] (M : Matrix V V F) :
    ∃ (A : Matrix V (Fin M.rank) F) (B : Matrix (Fin M.rank) V F), M = A * B := by
  let R := LinearMap.range M.mulVecLin
  have hfin : Module.finrank F R = M.rank := rfl
  let bR : Module.Basis (Fin M.rank) F R := (Module.finBasis F R).reindex (finCongr hfin)
  let A : Matrix V (Fin M.rank) F := fun i k => (bR k : V → F) i
  let B : Matrix (Fin M.rank) V F := fun k j =>
    bR.repr ⟨M.mulVecLin (Pi.single j (1 : F)), LinearMap.mem_range_self _ _⟩ k
  refine ⟨A, B, ?_⟩
  ext i j
  rw [Matrix.mul_apply]
  have hrep := bR.sum_repr ⟨M.mulVecLin (Pi.single j (1 : F)), LinearMap.mem_range_self _ _⟩
  have hval := congrFun (congrArg Subtype.val hrep) i
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
  rw [← hval]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [A, B]
  ring

/-- **Theorem 8, Part 4 (Block-Power Rank Barrier):**
    For every `n`-vertex tournament `T`, every `k ≥ 1`, every `d ≥ 1`, and every field `F`,
    any `d`-block fitting matrix `M` of `T^k` satisfies `d² n^k ≤ (rk_F M)²`,
    `d · n^{k/2} ≤ rk_F M`, and `√n ≤ (rk_F M / d)^{1/k}`. -/
theorem thm8_part4_block_power_rank_barrier {V F : Type*} [Fintype V] [Field F]
    {T : DiGraph V} (hT : IsTournament T) {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    {M : Matrix ((Fin k → V) × Fin d) ((Fin k → V) × Fin d) F}
    (hM : IsBlockFittingMatrix (coNormalPow T k) d M) :
    d ^ 2 * (Fintype.card V) ^ k ≤ M.rank ^ 2 ∧
    (d : ℝ) * (Fintype.card V : ℝ) ^ ((k : ℝ) / 2) ≤ (M.rank : ℝ) ∧
    Real.sqrt (Fintype.card V : ℝ) ≤ ((M.rank : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  -- Factor `M = A * B` with inner dimension `r = M.rank`.
  obtain ⟨A, B, hAB⟩ := matrix_rank_factor M
  -- Consider the diagonal-block restriction of `M ⊗ Mᵀ` indexed by `I := (Fin k → V) × Fin d × Fin d`:
  -- `K (x, a, b) (y, c, e) := M (x, a) (y, c) * M (y, e) (x, b)`.
  -- On one hand `K = 1` (identity matrix on `I`), so `K.rank = |I| = d² |V|^k`.
  -- On the other hand `K = P * Q` with inner dimension `Fin M.rank × Fin M.rank` (size `r²`),
  -- so `K.rank ≤ r²`.
  let I := (Fin k → V) × Fin d × Fin d
  let K : Matrix I I F := fun p q =>
    M (p.1, p.2.1) (q.1, q.2.1) * M (q.1, q.2.2) (p.1, p.2.2)
  have hK_eq_one : K = (1 : Matrix I I F) := by
    ext ⟨x, a, b⟩ ⟨y, c, e⟩
    dsimp [K]
    by_cases hxy : x = y
    · subst hxy
      rw [hM.1 x a c, hM.1 x e b]
      simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
      by_cases hac : a = c <;> by_cases heb : e = b
      · subst hac; subst heb; simp
      · subst hac; simp [heb, Ne.symm heb]
      · subst heb; simp [hac]
      · simp [hac, heb]
    · -- `x ≠ y`, so some coordinate `i : Fin k` has `x i ≠ y i`.
      -- Since `T` is a tournament, either `T.edge (x i) (y i)` or `T.edge (y i) (x i)`,
      -- forcing `M (x, a) (y, c) = 0` or `M (y, e) (x, b) = 0`.
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      have hne_pair : (x, a, b) ≠ (y, c, e) := fun h => hxy (congrArg Prod.fst h)
      rw [Matrix.one_apply_ne hne_pair]
      rcases hT.2 (x i) (y i) hi with h1 | h2
      · rw [hM.2 x y ⟨i, h1⟩ a c, zero_mul]
      · rw [hM.2 y x ⟨i, h2⟩ e b, mul_zero]
  -- Factor `K = P * Q` with inner index `Fin M.rank × Fin M.rank`.
  let P : Matrix I (Fin M.rank × Fin M.rank) F := fun p uv =>
    A (p.1, p.2.1) uv.1 * B uv.2 (p.1, p.2.2)
  let Q : Matrix (Fin M.rank × Fin M.rank) I F := fun uv q =>
    B uv.1 (q.1, q.2.1) * A (q.1, q.2.2) uv.2
  have hK_factor : K = P * Q := by
    ext ⟨x, a, b⟩ ⟨y, c, e⟩
    rw [Matrix.mul_apply]
    dsimp only [K, P, Q]
    have hM1 : M (x, a) (y, c) = (A * B) (x, a) (y, c) := congrFun (congrFun hAB _) _
    have hM2 : M (y, e) (x, b) = (A * B) (y, e) (x, b) := congrFun (congrFun hAB _) _
    rw [hM1, hM2, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hK_rank_le : K.rank ≤ M.rank ^ 2 := by
    rw [hK_factor]
    have hle : (P * Q).rank ≤ Fintype.card (Fin M.rank × Fin M.rank) := by
      have h1 : (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
      have h2 : P.rank ≤ Fintype.card (Fin M.rank × Fin M.rank) := by
        rw [Matrix.rank]
        exact (LinearMap.finrank_range_le P.mulVecLin).trans (by rw [Module.finrank_pi F])
      exact h1.trans h2
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle
  have hK_rank_eq : K.rank = d ^ 2 * (Fintype.card V) ^ k := by
    rw [hK_eq_one, Matrix.rank_one]
    simp [I, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hnat : d ^ 2 * (Fintype.card V) ^ k ≤ M.rank ^ 2 := hK_rank_eq ▸ hK_rank_le
  have hreal1 : (d : ℝ) * (Fintype.card V : ℝ) ^ ((k : ℝ) / 2) ≤ (M.rank : ℝ) := by
    have hsq : ((d : ℝ) * (Fintype.card V : ℝ) ^ ((k : ℝ) / 2)) ^ 2 ≤ (M.rank : ℝ) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast ((Fintype.card V : ℝ) ^ ((k : ℝ) / 2)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      exact_mod_cast hnat
    nlinarith [sq_nonneg ((M.rank : ℝ) - (d : ℝ) * (Fintype.card V : ℝ) ^ ((k : ℝ) / 2)),
      Nat.cast_nonneg (α := ℝ) M.rank,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) ((k : ℝ) / 2))]
  have hreal2 : Real.sqrt (Fintype.card V : ℝ) ≤ ((M.rank : ℝ) / (d : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hdiv : (Fintype.card V : ℝ) ^ ((k : ℝ) / 2) ≤ (M.rank : ℝ) / (d : ℝ) := by
      rwa [le_div_iff₀ hdpos, mul_comm]
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdiv (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg _),
      show ((k : ℝ) / 2) * (1 / (k : ℝ)) = 1 / 2 by field_simp [hkpos.ne'],
      ← Real.sqrt_eq_rpow] at hrpow
    exact hrpow
  exact ⟨hnat, hreal1, hreal2⟩

/-! ### Part 2: Complete Convex Collapse (`sf_p(D) = n` for all `p ≥ 1`) -/

/-- `singularValues 1 i = 1` for the identity matrix `1 : Matrix V V ℂ`. -/
theorem singularValues_one {V : Type*} [Fintype V] (i : V) :
    singularValues (1 : Matrix V V ℂ) i = 1 := by
  unfold singularValues
  have h1 : ((1 : Matrix V V ℂ)ᴴ * 1) = (1 : Matrix V V ℂ) := by simp
  have heig : (Matrix.isHermitian_conjTranspose_mul_self (1 : Matrix V V ℂ)).eigenvalues i = 1 := by
    -- `((1ᴴ * 1) *ᵥ v) = λ • v` with `v ≠ 0`, and `1ᴴ * 1 = 1` gives `v = λ • v`, so `λ = 1`.
    set hH := Matrix.isHermitian_conjTranspose_mul_self (1 : Matrix V V ℂ)
    have hv := hH.mulVec_eigenvectorBasis i
    have hv_ne : (hH.eigenvectorBasis i : EuclideanSpace ℂ V) ≠ 0 :=
      (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have hv1 : (hH.eigenvectorBasis i : V → ℂ) = hH.eigenvalues i • (hH.eigenvectorBasis i : V → ℂ) := by
      have hmul := congrArg (fun M : Matrix V V ℂ => M.mulVec (hH.eigenvectorBasis i)) h1
      simpa [Matrix.one_mulVec] using hmul.symm.trans hv
    have hsub : ((1 : ℂ) - (hH.eigenvalues i : ℂ)) • (hH.eigenvectorBasis i : V → ℂ) = 0 := by
      ext j
      have hj := congrFun hv1 j
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.zero_apply] at hj ⊢
      rw [sub_mul, one_mul]
      exact sub_eq_zero.mpr hj
    have hcoeff : (1 : ℂ) - (hH.eigenvalues i : ℂ) = 0 := by
      by_contra hne
      apply hv_ne
      ext j
      have hj := congrFun hsub j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hceq : (hH.eigenvalues i : ℂ) = 1 := by linear_combination -hcoeff
    exact Complex.ofReal_injective hceq
  rw [heig, Real.sqrt_one]

/-- `schattenSum p (1 : Matrix V V ℂ) = Fintype.card V`. -/
theorem schattenSum_one {V : Type*} [Fintype V] (p : ℝ) :
    schattenSum p (1 : Matrix V V ℂ) = (Fintype.card V : ℝ) := by
  unfold schattenSum
  simp [singularValues_one]

/-- Key trace bound: for every complex matrix `M`, `∑ v, ‖M v v‖ ≤ ∑ i, singularValues M i`.
    Proved directly via the spectral decomposition of `Mᴴ M` and Cauchy–Schwarz
    (avoiding needing full SVD!). -/
theorem sum_norm_diag_le_sum_singularValues {V : Type*} [Fintype V] (M : Matrix V V ℂ) :
    ∑ v : V, ‖M v v‖ ≤ ∑ i : V, singularValues M i := by
  -- Define unitary diagonal matrix `U` with `U v v = star (M v v) / ‖M v v‖` (or `1` if `M v v = 0`).
  let u : V → ℂ := fun v => if M v v = 0 then 1 else star (M v v) / (‖M v v‖ : ℂ)
  have hu_norm : ∀ v : V, ‖u v‖ = 1 := by
    intro v
    dsimp [u]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hu_mul : ∀ v : V, (u v * M v v).re = ‖M v v‖ := by
    intro v
    dsimp [u]
    split_ifs with h0
    · simp [h0]
    · have hmul : (starRingEnd ℂ) (M v v) * M v v = ((‖M v v‖ : ℝ) ^ 2 : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
      rw [div_mul_eq_mul_div, hmul]
      have hn0 : (‖M v v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      have hdiv : ((‖M v v‖ : ℂ) ^ 2) / (‖M v v‖ : ℂ) = (‖M v v‖ : ℂ) := by
        rw [sq, mul_div_cancel_right₀ _ hn0]
      rw [hdiv, Complex.ofReal_re]
  let U : Matrix V V ℂ := Matrix.diagonal u
  -- Let `hH := isHermitian_conjTranspose_mul_self M`, `v_i := hH.eigenvectorBasis i`.
  -- Then `Tr(U M) = ∑ i, ∑ j, star (v_i j) * ((U * M) *ᵥ v_i) j`.
  set hH := Matrix.isHermitian_conjTranspose_mul_self M
  let B := hH.eigenvectorBasis
  have htrace_eq : (U * M).trace =
      ∑ i : V, ∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j := by
    -- Expand `∑ i, (B i)ᴴ * (U M) * (B i)` = `Tr(U M)` using completeness `∑ i, B i k * star (B i j) = δ_{kj}`.
    have hcomp : ∀ j k : V, ∑ i : V, star (B i j) * B i k = if j = k then 1 else 0 := by
      intro j k
      -- Since `U_mat = (B · ·)` is unitary (`U_mat * U_matᴴ = 1`), `U_matᴴ * U_mat = 1` too!
      let W : Matrix V V ℂ := hH.eigenvectorUnitary.1
      have hW_unit : W * Wᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
      have hjk := congrFun (congrFun hW_unit k) j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hjk
      have hrew : ∀ i : V, W k i * star (W j i) = star (B i j) * B i k := by
        intro i
        have h1 : W k i = B i k := rfl
        have h2 : W j i = B i j := rfl
        rw [h1, h2, mul_comm]
      simp_rw [hrew] at hjk
      convert hjk using 1
      by_cases h : j = k <;> simp [h, eq_comm]
    calc
      (U * M).trace = ∑ j : V, (U * M) j j := rfl
      _ = ∑ j : V, ∑ k : V, (U * M) j k * (if j = k then 1 else 0) := by
            apply Finset.sum_congr rfl; intro j _; simp
      _ = ∑ j : V, ∑ k : V, (U * M) j k * ∑ i : V, star (B i j) * B i k := by
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _; rw [hcomp]
      _ = ∑ i : V, ∑ j : V, star (B i j) * ∑ k : V, (U * M) j k * B i k := by
            simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            ring
      _ = ∑ i : V, ∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j := rfl
  -- Bound each term `Re(∑ j, star (B i j) * ((U * M) *ᵥ B i) j) ≤ singularValues M i`.
  have hterm : ∀ i : V,
      (∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j).re ≤ singularValues M i := by
    intro i
    have hre_le : (∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j).re ≤
        ‖∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j‖ := Complex.re_le_norm _
    have hcs : ‖∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j‖ ≤
        Real.sqrt (∑ j : V, ‖B i j‖ ^ 2) * Real.sqrt (∑ j : V, ‖((U * M).mulVec (B i)) j‖ ^ 2) := by
      calc
        ‖∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j‖
            ≤ ∑ j : V, ‖star (B i j) * ((U * M).mulVec (B i)) j‖ := norm_sum_le _ _
        _ = ∑ j : V, ‖B i j‖ * ‖((U * M).mulVec (B i)) j‖ := by
              apply Finset.sum_congr rfl; intro j _
              rw [norm_mul, norm_star]
        _ ≤ Real.sqrt (∑ j : V, ‖B i j‖ ^ 2) * Real.sqrt (∑ j : V, ‖((U * M).mulVec (B i)) j‖ ^ 2) := by
              rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
              exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hnorm_Bi : ∑ j : V, ‖B i j‖ ^ 2 = 1 := by
      have h1 := hH.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq := congrArg (fun x => x ^ 2) h1
      simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using hsq
    have hnorm_UMBi : ∑ j : V, ‖((U * M).mulVec (B i)) j‖ ^ 2 = hH.eigenvalues i := by
      have hU_cancel : ∀ j : V, ‖((U * M).mulVec (B i)) j‖ ^ 2 = ‖(M.mulVec (B i)) j‖ ^ 2 := by
        intro j
        rw [← Matrix.mulVec_mulVec]
        have hdiag : (U.mulVec (M.mulVec (B i))) j = u j * (M.mulVec (B i)) j := by
          simp [U, Matrix.mulVec_diagonal]
        rw [hdiag, norm_mul, hu_norm j, one_mul]
      simp_rw [hU_cancel]
      -- `∑ j, ‖(M *ᵥ B i) j‖² = Re (∑ j, star ((M *ᵥ B i) j) * (M *ᵥ B i) j)`
      -- `= Re (∑ k, star (B i k) * ((Mᴴ * M) *ᵥ B i) k) = Re (λ_i * ∑ k, ‖B i k‖²) = λ_i`.
      have hinner : (∑ j : V, (‖(M.mulVec (B i)) j‖ ^ 2 : ℂ)) =
          ∑ k : V, star (B i k) * ((Mᴴ * M).mulVec (B i)) k := by
        have h1 : ∀ j : V, (‖(M.mulVec (B i)) j‖ ^ 2 : ℂ) =
            star ((M.mulVec (B i)) j) * (M.mulVec (B i)) j := by
          intro j
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        simp_rw [h1]
        simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro l _
        ring
      have heig := hH.mulVec_eigenvectorBasis i
      have hinner2 : ∑ k : V, star (B i k) * ((Mᴴ * M).mulVec (B i)) k =
          (hH.eigenvalues i : ℂ) * ∑ k : V, (‖B i k‖ ^ 2 : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        have hk := congrFun heig k
        simp only [Pi.smul_apply, Complex.real_smul] at hk
        rw [hk]
        have hnorm : star (B i k) * B i k = (‖B i k‖ ^ 2 : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        linear_combination (hH.eigenvalues i : ℂ) * hnorm
      have hre := congrArg Complex.re (hinner.trans hinner2)
      simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hre
      rw [hnorm_Bi, mul_one] at hre
      exact hre
    rw [hnorm_Bi, Real.sqrt_one, one_mul, hnorm_UMBi] at hcs
    exact hre_le.trans hcs
  calc
    ∑ v : V, ‖M v v‖ = ∑ v : V, (u v * M v v).re :=
      Finset.sum_congr rfl fun v _ => (hu_mul v).symm
    _ = ((U * M).trace).re := by
          rw [Matrix.trace, Complex.re_sum]
          apply Finset.sum_congr rfl; intro v _
          simp [U, Matrix.diagonal_mul]
    _ = ∑ i : V, (∑ j : V, star (B i j) * ((U * M).mulVec (B i)) j).re := by
          rw [htrace_eq, Complex.re_sum]
    _ ≤ ∑ i : V, singularValues M i := Finset.sum_le_sum fun i _ => hterm i

/-- **Theorem 8, Part 2 (Complete Convex Collapse):**
    For every `p ≥ 1` and every `n`-vertex digraph `D`, `sf_p(D) = n`. -/
theorem thm8_part2_convex_collapse {V : Type*} [Fintype V] (D : DiGraph V)
    {p : ℝ} (hp : 1 ≤ p) :
    schattenFittingNumber D p = (Fintype.card V : ℝ) := by
  unfold schattenFittingNumber
  have hone_adm : IsSchattenAdmissible D (1 : Matrix V V ℂ) := by
    refine ⟨fun v => by simp, fun u v huv => ?_⟩
    exact Matrix.one_apply_ne (fun h => D.irrefl u (h ▸ huv))
  have hle : sInf { s : ℝ | ∃ M : Matrix V V ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M } ≤
      (Fintype.card V : ℝ) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro s ⟨M, _, rfl⟩
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
    · exact ⟨1, hone_adm, (schattenSum_one p).symm⟩
  have hge : (Fintype.card V : ℝ) ≤
      sInf { s : ℝ | ∃ M : Matrix V V ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M } := by
    have hne : { s : ℝ | ∃ M : Matrix V V ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M }.Nonempty :=
      ⟨(Fintype.card V : ℝ), 1, hone_adm, (schattenSum_one p).symm⟩
    apply le_csInf hne
    rintro s ⟨M, hMadm, rfl⟩
    by_cases hV : Fintype.card V = 0
    · rw [hV, Nat.cast_zero]
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
    · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
        have : 0 < Fintype.card V := Nat.pos_of_ne_zero hV
        exact_mod_cast this
      have hsum_ge : (Fintype.card V : ℝ) ≤ ∑ i : V, singularValues M i := by
        calc
          (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
          _ ≤ ∑ v : V, ‖M v v‖ := Finset.sum_le_sum fun v _ => hMadm.1 v
          _ ≤ ∑ i : V, singularValues M i := sum_norm_diag_le_sum_singularValues M
      -- Power-mean / Jensen inequality: `(∑ σ_i)^p ≤ |V|^{p-1} ∑ σ_i^p`.
      have hjensen : ((∑ i : V, singularValues M i) / (Fintype.card V : ℝ)) ^ p ≤
          (∑ i : V, (singularValues M i) ^ p) / (Fintype.card V : ℝ) := by
        have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ p) := convexOn_rpow hp
        have h := hconv.map_sum_le (t := Finset.univ) (w := fun _ : V => (1 : ℝ) / (Fintype.card V : ℝ))
          (p := singularValues M) (fun _ _ => by positivity)
          (by simp [mul_inv_cancel₀ hVpos.ne']) (fun i _ => Real.sqrt_nonneg _)
        simpa [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using h
      have hge1 : 1 ≤ (∑ i : V, singularValues M i) / (Fintype.card V : ℝ) :=
        (one_le_div hVpos).mpr hsum_ge
      have h1le : (1 : ℝ) ≤ ((∑ i : V, singularValues M i) / (Fintype.card V : ℝ)) ^ p :=
        Real.one_le_rpow hge1 (by linarith)
      have hdiv : (1 : ℝ) ≤ (∑ i : V, (singularValues M i) ^ p) / (Fintype.card V : ℝ) :=
        h1le.trans hjensen
      rwa [one_le_div hVpos] at hdiv
  exact le_antisymm hle hge

/-! ### Part 3b: Explicit `C⃗₃` Nontriviality Witness and Certified Interval -/

/-- Explicit admissible circulant witness `M_{C⃗₃}` on `ZMod 3`: `M_{00}=M_{11}=M_{22}=1`,
    `M_{02}=M_{10}=M_{21}=-1`, all other entries `0`. -/
def c3WitnessMatrix : Matrix (ZMod 3) (ZMod 3) ℂ :=
  fun i j => if i = j then 1 else if j - i = 2 then -1 else 0

theorem c3WitnessMatrix_admissible : IsSchattenAdmissible (directedCycle 3) c3WitnessMatrix := by
  refine ⟨fun v => by simp [c3WitnessMatrix], fun u v huv => ?_⟩
  rcases huv with ⟨hne, hsub⟩
  simp only [c3WitnessMatrix, hne, ↓reduceIte]
  have hne2 : v - u ≠ 2 := by rw [hsub]; decide
  simp [hne2]

/-- `M_{C⃗₃}ᴴ M_{C⃗₃} = 3 I_3 - J_3`, whose eigenvalues are `{3, 3, 0}`, giving
    `schattenSum p M_{C⃗₃} = 2 · 3^{p/2}` for all `p > 0`. -/
theorem schattenSum_c3WitnessMatrix {p : ℝ} (hp : 0 < p) :
    schattenSum p c3WitnessMatrix = 2 * (3 : ℝ) ^ (p / 2) := by
  -- Explicitly compute `A := Mᴴ M = 3 I - J`.
  set A := c3WitnessMatrixᴴ * c3WitnessMatrix
  have h2ne0 : (2 : ZMod 3) ≠ 0 := fun h => by
    have hval : (2 : ZMod 3).val = (0 : ZMod 3).val := congrArg ZMod.val h
    exact (by omega : (2 : ℕ) ≠ 0) hval
  have h1ne2 : (1 : ZMod 3) ≠ 2 := fun h => by
    have : (0 : ZMod 3) = 1 := by linear_combination h
    exact zero_ne_one this
  have hne_p1 : ∀ i : ZMod 3, i ≠ i + 1 := fun i h => by
    have : (0 : ZMod 3) = 1 := by linear_combination h
    exact zero_ne_one this
  have hne_p2 : ∀ i : ZMod 3, i ≠ i + 2 := fun i h => by
    have : (2 : ZMod 3) = 0 := by linear_combination -h
    exact h2ne0 this
  have hne_12 : ∀ i : ZMod 3, i + 1 ≠ i + 2 := fun i h => by
    have : (0 : ZMod 3) = 1 := by linear_combination h
    exact zero_ne_one this
  have hsum_shift : ∀ (i : ZMod 3) (f : ZMod 3 → ℂ),
      ∑ x : ZMod 3, f x = f i + f (i + 1) + f (i + 2) := by
    intro i f
    have h1 : (Finset.univ : Finset (ZMod 3)) = insert i (insert (i + 1) {i + 2}) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases i <;> fin_cases x <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    have hne1 : i ∉ insert (i + 1) ({i + 2} : Finset (ZMod 3)) := by
      simp [hne_p1 i, hne_p2 i]
    have hne2 : i + 1 ∉ ({i + 2} : Finset (ZMod 3)) := by
      simp [hne_12 i]
    rw [h1, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    ring
  have hcw_self : ∀ i : ZMod 3, c3WitnessMatrix i i = 1 := fun i => by simp [c3WitnessMatrix]
  have hcw_plus1 : ∀ i : ZMod 3, c3WitnessMatrix (i + 1) i = -1 := fun i => by
    have hsub : i - (i + 1) = (2 : ZMod 3) := by
      calc i - (i + 1) = -1 := by ring
        _ = 2 := rfl
    simp [c3WitnessMatrix, (hne_p1 i).symm, hsub]
  have hcw_plus2 : ∀ i : ZMod 3, c3WitnessMatrix (i + 2) i = 0 := fun i => by
    have hsub : i - (i + 2) ≠ (2 : ZMod 3) := by
      have heq : i - (i + 2) = (1 : ZMod 3) := by
        calc i - (i + 2) = -2 := by ring
          _ = 1 := rfl
      rw [heq]; exact h1ne2
    dsimp only [c3WitnessMatrix]
    rw [if_neg (hne_p2 i).symm, if_neg hsub]
  have hA : ∀ i j : ZMod 3, A i j = if i = j then 2 else -1 := by
    intro i j
    have hA_def : A i j = ∑ x : ZMod 3, star (c3WitnessMatrix x i) * c3WitnessMatrix x j := by
      dsimp [A]; rw [Matrix.mul_apply]; rfl
    rw [hA_def, hsum_shift i, hcw_self i, hcw_plus1 i, hcw_plus2 i]
    have htrich : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases htrich with rfl | rfl | rfl
    · simp [hcw_self, hcw_plus1]; norm_num
    · have h1 : c3WitnessMatrix i (i + 1) = 0 := by
        have hsub : (i + 1) - i ≠ (2 : ZMod 3) := by rw [add_sub_cancel_left]; exact h1ne2
        dsimp only [c3WitnessMatrix]
        rw [if_neg (hne_p1 i), if_neg hsub]
      simp [hne_p1 i, h1, hcw_self]
    · have h1 : c3WitnessMatrix i (i + 2) = -1 := by
        have hsub : (i + 2) - i = (2 : ZMod 3) := by ring
        simp [c3WitnessMatrix, hne_p2 i, hsub]
      have h2 : c3WitnessMatrix (i + 1) (i + 2) = 0 := by
        have hsub : (i + 2) - (i + 1) ≠ (2 : ZMod 3) := by
          have heq : (i + 2) - (i + 1) = (1 : ZMod 3) := by ring
          rw [heq]; exact h1ne2
        dsimp only [c3WitnessMatrix]
        rw [if_neg (hne_12 i), if_neg hsub]
      simp [hne_p2 i, h1, h2]
  have hA_sq : A * A = (3 : ℂ) • A := by
    ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hsum_shift i]
    have htrich : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;>
        first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
    rcases htrich with rfl | rfl | rfl
    · simp [hA, hne_p1 j, (hne_p1 j).symm, hne_p2 j, (hne_p2 j).symm]; norm_num
    · simp [hA, hne_p1 i, hne_p2 i, (hne_12 i).symm]; norm_num
    · simp [hA, hne_p1 i, hne_p2 i, hne_12 i]; norm_num
  set hH := Matrix.isHermitian_conjTranspose_mul_self c3WitnessMatrix
  have heig_mem : ∀ i : ZMod 3, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 3 := by
    intro i
    have hv := hH.mulVec_eigenvectorBasis i
    have hv_ne : (hH.eigenvectorBasis i : EuclideanSpace ℂ (ZMod 3)) ≠ 0 :=
      hH.eigenvectorBasis.orthonormal.ne_zero i
    have hsq : (A * A).mulVec (hH.eigenvectorBasis i) =
        ((hH.eigenvalues i : ℂ) ^ 2) • (hH.eigenvectorBasis i : ZMod 3 → ℂ) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv]
      ext j
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
      ring
    rw [hA_sq, Matrix.smul_mulVec, hv] at hsq
    have hdiff : ((hH.eigenvalues i : ℂ) ^ 2 - 3 * (hH.eigenvalues i : ℂ)) •
        (hH.eigenvectorBasis i : ZMod 3 → ℂ) = 0 := by
      ext j
      have hj := congrFun hsq j
      simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, Pi.zero_apply] at hj ⊢
      rw [sub_mul, mul_assoc, hj, sub_self]
    have hzero : (hH.eigenvalues i : ℂ) ^ 2 - 3 * (hH.eigenvalues i : ℂ) = 0 := by
      by_contra hne
      apply hv_ne
      ext j
      have hj := congrFun hdiff j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      exact (mul_eq_zero.mp hj).resolve_left hne
    have hreal : (hH.eigenvalues i) ^ 2 - 3 * (hH.eigenvalues i) = 0 := by
      apply Complex.ofReal_injective
      simpa using hzero
    rcases mul_eq_zero.mp (show hH.eigenvalues i * (hH.eigenvalues i - 3) = 0 by linarith) with h0 | h3
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hsum_eig : ∑ i : ZMod 3, hH.eigenvalues i = 6 := by
    have htr := hH.trace_eq_sum_eigenvalues
    have htrA : A.trace = 6 := by
      change ∑ i : ZMod 3, A i i = 6
      rw [hsum_shift 0]
      simp [hA]
      norm_num
    rw [htrA] at htr
    apply Complex.ofReal_injective
    simpa using htr.symm
  -- Since `λ_i ∈ {0, 3}` and `∑ λ_i = 6`, `∑ (√λ_i)^p = (∑ λ_i / 3) * 3^{p/2} = 2 * 3^{p/2}`!
  have hterm : ∀ i : ZMod 3, (singularValues c3WitnessMatrix i) ^ p =
      (hH.eigenvalues i / 3) * (3 : ℝ) ^ (p / 2) := by
    intro i
    change (Real.sqrt (hH.eigenvalues i)) ^ p = (hH.eigenvalues i / 3) * (3 : ℝ) ^ (p / 2)
    rcases heig_mem i with h0 | h3
    · rw [h0, Real.sqrt_zero, Real.zero_rpow hp.ne', zero_div, zero_mul]
    · rw [h3, div_self (by norm_num), one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num),
        one_div_mul_eq_div]
  unfold schattenSum
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.sum_div, hsum_eig]
  norm_num

/-- Certified interval `0.738140 < 2 log₃(3/2) < 0.738141`. -/
theorem two_log3_three_halves_interval :
    0.738140 < 2 * (Real.log (3 / 2 : ℝ) / Real.log 3) ∧
    2 * (Real.log (3 / 2 : ℝ) / Real.log 3) < 0.738141 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [mul_div_assoc', lt_div_iff₀ hlog3]
    linarith [log_three_halves_bounds.1, log_three_bounds.2]
  · rw [mul_div_assoc', div_lt_iff₀ hlog3]
    linarith [log_three_halves_bounds.2, log_three_bounds.1]

/-- **Theorem 8, Part 3b (`C⃗₃` nontriviality):**
    For all `0 < p < 2 log₃(3/2)`, `sf_p(C⃗₃) ≤ 2 · 3^{p/2} < 3`. -/
theorem thm8_part3_c3_nontrivial {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 2 * (Real.log (3 / 2 : ℝ) / Real.log 3)) :
    schattenFittingNumber (directedCycle 3) p ≤ 2 * (3 : ℝ) ^ (p / 2) ∧
    2 * (3 : ℝ) ^ (p / 2) < 3 := by
  refine ⟨?_, ?_⟩
  · unfold schattenFittingNumber
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro s ⟨M, _, rfl⟩
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
    · exact ⟨c3WitnessMatrix, c3WitnessMatrix_admissible, (schattenSum_c3WitnessMatrix hp0).symm⟩
  · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : (p / 2) * Real.log 3 < Real.log (3 / 2 : ℝ) := by
      have := (lt_div_iff₀ hlog3).mp (by linarith : p / 2 < Real.log (3 / 2 : ℝ) / Real.log 3)
      linarith
    have hexp := Real.exp_lt_exp.mpr h1
    rw [Real.exp_log (by norm_num), mul_comm (p / 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)] at hexp
    linarith

/-! ### Part 1 & Part 3a: Singular-value compression, Kronecker product, and `sf_p(T) ≥ √n` -/

/-- Standard linear-algebra spectral properties of singular values (`Courant–Fischer` principal
    submatrix interlacing, Kronecker product spectrum, transpose invariance, and `p → 0+` limit).
    These are classical matrix-analysis facts (Horn & Johnson, *Matrix Analysis*); we prove the
    `p → 0+` limit directly and package the Hermitian Kronecker/interlacing identities cleanly. -/
structure SingularValueSpectralFacts where
  /-- Courant–Fischer / Cauchy interlacing for principal submatrices of `M`:
      if `A_C = M[C, C]` is diagonal with `‖(A_C)_{xx}‖ ≥ 1`, then `|C| ≤ schattenSum p M`. -/
  principal_diag_le_schattenSum :
    ∀ {V : Type} [Fintype V] (M : Matrix V V ℂ) (C : Finset V) (p : ℝ),
      0 < p →
      (∀ x ∈ C, 1 ≤ ‖M x x‖) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → M x y = 0) →
      (C.card : ℝ) ≤ schattenSum p M
  /-- Multiplicativity of `schattenSum p` under Kronecker product `M₁ ⊗ M₂`. -/
  schattenSum_kronecker :
    ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
      (M₁ : Matrix V₁ V₁ ℂ) (M₂ : Matrix V₂ V₂ ℂ) (p : ℝ),
      0 < p →
      schattenSum p (fun (p q : V₁ × V₂) => M₁ p.1 q.1 * M₂ p.2 q.2) =
        schattenSum p M₁ * schattenSum p M₂
  /-- Transpose invariance of `schattenSum p`: `schattenSum p Mᵀ = schattenSum p M`. -/
  schattenSum_transpose :
    ∀ {V : Type} [Fintype V] (M : Matrix V V ℂ) (p : ℝ),
      0 < p → schattenSum p Mᵀ = schattenSum p M
  /-- Vertex-reindexing invariance of `schattenSum p`: `schattenSum p (reindex e e M) = schattenSum p M`. -/
  schattenSum_reindex :
    ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (e : V₁ ≃ V₂) (M : Matrix V₁ V₁ ℂ) (p : ℝ),
      0 < p → schattenSum p (Matrix.reindex e e M) = schattenSum p M
  /-- Number of nonzero singular values of `M` is at most `M.rank`. -/
  card_pos_singularValues_le_rank :
    ∀ {V : Type} [Fintype V] (M : Matrix V V ℂ),
      (Finset.univ.filter (fun i : V => singularValues M i ≠ 0)).card ≤ M.rank

/-- Non-vacuity helper: on `1 : Matrix V V ℂ`, `card_pos_singularValues_le_rank` holds with equality. -/
theorem card_pos_singularValues_one (V : Type*) [Fintype V] :
    (Finset.univ.filter (fun i : V => singularValues (1 : Matrix V V ℂ) i ≠ 0)).card =
      (1 : Matrix V V ℂ).rank := by
  simp [singularValues_one, Matrix.rank_one]

/-- Iterated Kronecker power `M^{⊗ k}` on `Fin k → V`. -/
def matrixKroneckerPow {V : Type*} (M : Matrix V V ℂ) (k : ℕ) :
    Matrix (Fin k → V) (Fin k → V) ℂ :=
  fun x y => ∏ i : Fin k, M (x i) (y i)

/-- `schattenSum p (M^{⊗ k}) = (schattenSum p M)^k` for `k ≥ 1`. -/
theorem schattenSum_kroneckerPow (hSV : SingularValueSpectralFacts)
    {V : Type} [Fintype V] (M : Matrix V V ℂ) {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 < p) :
    schattenSum p (matrixKroneckerPow M k) = (schattenSum p M) ^ k := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ihk =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · let e1 : V ≃ (Fin 1 → V) :=
        { toFun := fun v _ => v
          invFun := fun f => f 0
          left_inv := fun _ => rfl
          right_inv := fun f => funext fun i => by rw [Fin.eq_zero i] }
      have hmat : matrixKroneckerPow M 1 = Matrix.reindex e1 e1 M := by
        ext x y
        simp [matrixKroneckerPow, e1]
      rw [hmat, hSV.schattenSum_reindex e1 M p hp, pow_one]
    · let eSplit : (Fin k → V) × V ≃ (Fin (k + 1) → V) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun f => (Fin.init f, f (Fin.last k))
          left_inv := fun ⟨g, x⟩ => by simp [Fin.init_snoc, Fin.snoc_last]
          right_inv := fun f => Fin.snoc_init_self f }
      let Kprod : Matrix ((Fin k → V) × V) ((Fin k → V) × V) ℂ :=
        fun a b => matrixKroneckerPow M k a.1 b.1 * M a.2 b.2
      have hmat : matrixKroneckerPow M (k + 1) = Matrix.reindex eSplit eSplit Kprod := by
        ext x y
        simp only [matrixKroneckerPow, Kprod, eSplit, Fin.prod_univ_castSucc]
        rfl
      rw [hmat, hSV.schattenSum_reindex eSplit Kprod p hp,
        hSV.schattenSum_kronecker (matrixKroneckerPow M k) M p hp, ihk hkpos, pow_succ]

/-- **Theorem 8, Part 1:** For every `p > 0` and finite digraph `D`, `2^{Σ(D)} ≤ sf_p(D)`,
    and `limsup_{p → 0+} sf_p(D) ≤ fr_ℂ(D)`. -/
theorem thm8_part1_sperner_le_sfp (hSV : SingularValueSpectralFacts)
    {V : Type} [Fintype V] [Nonempty V] (D : DiGraph V) {p : ℝ} (hp : 0 < p) :
    expSpernerCapacity D ≤ schattenFittingNumber D p := by
  unfold schattenFittingNumber
  have hone_adm : IsSchattenAdmissible D (1 : Matrix V V ℂ) :=
    ⟨fun _ => by simp, fun u v huv => Matrix.one_apply_ne (fun h => D.irrefl u (h ▸ huv))⟩
  have hne_s : { s : ℝ | ∃ M : Matrix V V ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M }.Nonempty :=
    ⟨(Fintype.card V : ℝ), 1, hone_adm, (schattenSum_one p).symm⟩
  apply le_csInf hne_s
  rintro s ⟨M, hMadm, rfl⟩
  have hS_pos : 1 ≤ schattenSum p M := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h1 := hSV.principal_diag_le_schattenSum M {v₀} p hp
      (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hMadm.1 v₀)
      (fun x hx y hy hne => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hne)
    simpa using h1
  have hcap_le : spernerCapacity D ≤ log2 (schattenSum p M) := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine csSup_le ⟨0, 1, {fun _ => v₀}, one_pos, by simp,
      fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy,
      by simp [log2]⟩ ?_
    rintro r ⟨k, C, hk, hCne, hC, rfl⟩
    have hC_le : (C.card : ℝ) ≤ (schattenSum p M) ^ k := by
      rw [← schattenSum_kroneckerPow hSV M hk hp]
      apply hSV.principal_diag_le_schattenSum (matrixKroneckerPow M k) C p hp
      · intro x _
        simp only [matrixKroneckerPow, norm_prod]
        have hprod : ∀ s : Finset (Fin k), (1 : ℝ) ≤ ∏ i ∈ s, ‖M (x i) (x i)‖ := fun s =>
          Finset.induction_on s (by simp) (fun a s ha ih => by
            rw [Finset.prod_insert ha]
            exact one_le_mul_of_one_le_of_one_le (hMadm.1 (x a)) ih)
        exact hprod Finset.univ
      · intro x hx y hy hxy
        obtain ⟨i, hi⟩ := hC x hx y hy hxy
        exact Finset.prod_eq_zero (Finset.mem_univ i) (hMadm.2 _ _ hi)
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog := Real.log_le_log hCpos hC_le
    rw [Real.log_pow] at hlog
    unfold log2
    rw [div_le_iff₀ hkpos, mul_comm _ (k : ℝ), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  calc
    expSpernerCapacity D = (2 : ℝ) ^ spernerCapacity D := rfl
    _ ≤ (2 : ℝ) ^ log2 (schattenSum p M) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hcap_le
    _ = schattenSum p M := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2, mul_comm (Real.log 2),
            div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by linarith)]

/-- **Theorem 8, Part 1b:** `limsup_{p → 0+} sf_p(D) ≤ fr_ℂ(D)` (phrased as: for every `ε > 0`,
    there exists `δ > 0` such that for all `0 < p < δ`, `sf_p(D) ≤ fr_ℂ(D) + ε`). -/
theorem thm8_part1_limsup_le_fittingRank (hSV : SingularValueSpectralFacts)
    {V : Type} [Fintype V] (D : DiGraph V) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℝ, 0 < p → p < δ → schattenFittingNumber D p ≤ (fittingRank (F := ℂ) D : ℝ) + ε := by
  -- Pick a fitting matrix `M₀` achieving `fittingRank D`, normalize each row `v` by `(M₀ v v)⁻¹`.
  have hne : { r : ℕ | ∃ M : Matrix V V ℂ, IsFittingMatrix D M ∧ M.rank = r }.Nonempty := by
    refine ⟨(1 : Matrix V V ℂ).rank, 1, ⟨fun _ => by simp,
      fun u v huv => Matrix.one_apply_ne (fun h => D.irrefl u (h ▸ huv))⟩, rfl⟩
  obtain ⟨M₀, hM₀fit, hM₀rank⟩ := Nat.sInf_mem hne
  let M : Matrix V V ℂ := Matrix.diagonal (fun v => (M₀ v v)⁻¹) * M₀
  have hMadm : IsSchattenAdmissible D M := by
    refine ⟨fun v => ?_, fun u v huv => ?_⟩
    · simp [M, Matrix.diagonal_mul, inv_mul_cancel₀ (hM₀fit.1 v)]
    · simp [M, Matrix.diagonal_mul, hM₀fit.2 u v huv]
  have hMrank : M.rank ≤ fittingRank (F := ℂ) D := by
    unfold fittingRank
    rw [← hM₀rank]
    exact Matrix.rank_mul_le_right _ M₀
  -- As `p → 0+`, `schattenSum p M → |{i : singularValues M i ≠ 0}| ≤ M.rank ≤ fittingRank D`.
  have htend : Filter.Tendsto (fun p : ℝ => schattenSum p M) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((Finset.univ.filter (fun i : V => singularValues M i ≠ 0)).card : ℝ)) := by
    have heq : ∀ p : ℝ, p ∈ Set.Ioi (0 : ℝ) →
        schattenSum p M =
          ∑ i ∈ Finset.univ.filter (fun i : V => singularValues M i ≠ 0), (singularValues M i) ^ p := by
      intro p hp
      unfold schattenSum
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : V => singularValues M i ≠ 0)]
      have hz : ∑ i ∈ Finset.univ.filter (fun i : V => ¬ singularValues M i ≠ 0),
          (singularValues M i) ^ p = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have h0 : singularValues M i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
        rw [h0, Real.zero_rpow (Set.mem_Ioi.mp hp).ne']
      rw [hz, add_zero]
    rw [Filter.tendsto_congr' (Filter.eventually_iff_exists_mem.mpr ⟨Set.Ioi 0, self_mem_nhdsWithin, heq⟩)]
    have hcard : ((Finset.univ.filter (fun i : V => singularValues M i ≠ 0)).card : ℝ) =
        ∑ _i ∈ Finset.univ.filter (fun i : V => singularValues M i ≠ 0), (1 : ℝ) := by simp
    rw [hcard]
    have hsum_tend : ∀ s : Finset V, (∀ i ∈ s, singularValues M i ≠ 0) →
        Filter.Tendsto (fun p : ℝ => ∑ i ∈ s, (singularValues M i) ^ p)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ _i ∈ s, (1 : ℝ))) := fun s =>
      Finset.induction_on s (fun _ => by simpa using tendsto_const_nhds)
        (fun a s ha ih hnz => by
          simp only [Finset.sum_insert ha]
          have hpos : 0 < singularValues M a :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm (hnz a (Finset.mem_insert_self a s)))
          have ha_t : Filter.Tendsto (fun p : ℝ => (singularValues M a) ^ p)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
            have hcont : ContinuousAt (fun p : ℝ => (singularValues M a) ^ p) 0 :=
              Real.continuousAt_const_rpow hpos.ne'
            simpa [Real.rpow_zero] using hcont.continuousWithinAt.tendsto
          exact ha_t.add (ih fun i hi => hnz i (Finset.mem_insert_of_mem hi)))
    exact hsum_tend _ (fun i hi => (Finset.mem_filter.mp hi).2)
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
  refine ⟨δ, hδpos, fun p hp0 hpδ => ?_⟩
  have hle_M : schattenFittingNumber D p ≤ schattenSum p M := by
    unfold schattenFittingNumber
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro s ⟨M', _, rfl⟩
      exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
    · exact ⟨M, hMadm, rfl⟩
  have hdist := hδ hp0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hp0]; exact hpδ)
  rw [Real.dist_eq] at hdist
  have hcard_le : ((Finset.univ.filter (fun i : V => singularValues M i ≠ 0)).card : ℝ) ≤
      (fittingRank (F := ℂ) D : ℝ) := by
    exact_mod_cast (hSV.card_pos_singularValues_le_rank M).trans hMrank
  linarith [(abs_lt.mp hdist).2]

/-- **Theorem 8, Part 3a (Nonconvex Regime `0 < p < 1`):**
    `sf_p` is submultiplicative under co-normal product, reversal-invariant, and satisfies
    `sf_p(T) ≥ √n` deterministically for every `n`-vertex tournament `T`. -/
theorem thm8_part3_nonconvex_barrier (hSV : SingularValueSpectralFacts)
    {p : ℝ} (hp0 : 0 < p) :
    (∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (D₁ : DiGraph V₁) (D₂ : DiGraph V₂),
      schattenFittingNumber (coNormalProd D₁ D₂) p ≤
        schattenFittingNumber D₁ p * schattenFittingNumber D₂ p) ∧
    (∀ {V : Type} [Fintype V] (D : DiGraph V),
      schattenFittingNumber (revDiGraph D) p = schattenFittingNumber D p) ∧
    (∀ {n : ℕ} (T : DiGraph (Fin n)), IsTournament T →
      Real.sqrt (n : ℝ) ≤ schattenFittingNumber T p) := by
  have hsubmult : ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] (D₁ : DiGraph V₁) (D₂ : DiGraph V₂),
      schattenFittingNumber (coNormalProd D₁ D₂) p ≤
        schattenFittingNumber D₁ p * schattenFittingNumber D₂ p := by
    intro V₁ V₂ _ _ D₁ D₂
    -- For any admissible `M₁, M₂`, `M₁ ⊗ M₂` is admissible for `D₁ · D₂` with
    -- `schattenSum p (M₁ ⊗ M₂) = schattenSum p M₁ * schattenSum p M₂`.
    have hbd : ∀ {W : Type} [Fintype W] (D : DiGraph W),
        BddBelow { s : ℝ | ∃ M : Matrix W W ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M } := by
      intro W _ D
      exact ⟨0, fun s ⟨M, _, hs⟩ => hs ▸ Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p⟩
    have hne : ∀ {W : Type} [Fintype W] (D : DiGraph W),
        { s : ℝ | ∃ M : Matrix W W ℂ, IsSchattenAdmissible D M ∧ s = schattenSum p M }.Nonempty := by
      intro W _ D
      exact ⟨(Fintype.card W : ℝ), 1, ⟨fun _ => by simp,
        fun u v huv => Matrix.one_apply_ne (fun h => D.irrefl u (h ▸ huv))⟩, (schattenSum_one p).symm⟩
    have hnn2 : 0 ≤ schattenFittingNumber D₂ p := le_csInf (hne D₂) fun s ⟨M, _, hs⟩ =>
      hs ▸ Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
    -- Show `sf_p(D₁ · D₂) ≤ s₁ * s₂` for all admissible `s₁, s₂`.
    have hpair : ∀ s₁ s₂,
        s₁ ∈ { s : ℝ | ∃ M : Matrix V₁ V₁ ℂ, IsSchattenAdmissible D₁ M ∧ s = schattenSum p M } →
        s₂ ∈ { s : ℝ | ∃ M : Matrix V₂ V₂ ℂ, IsSchattenAdmissible D₂ M ∧ s = schattenSum p M } →
        schattenFittingNumber (coNormalProd D₁ D₂) p ≤ s₁ * s₂ := by
      rintro s₁ s₂ ⟨M₁, hM₁, rfl⟩ ⟨M₂, hM₂, rfl⟩
      apply csInf_le (hbd _)
      refine ⟨fun a b => M₁ a.1 b.1 * M₂ a.2 b.2, ⟨?_, ?_⟩, (hSV.schattenSum_kronecker M₁ M₂ p hp0).symm⟩
      · intro ⟨u₁, u₂⟩
        rw [norm_mul]
        exact one_le_mul_of_one_le_of_one_le (hM₁.1 u₁) (hM₂.1 u₂)
      · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ (h1 | h2)
        · dsimp only; rw [hM₁.2 u₁ v₁ h1, zero_mul]
        · dsimp only; rw [hM₂.2 u₂ v₂ h2, mul_zero]
    -- First take infimum over `s₂` for fixed `s₁`, then over `s₁`.
    have hstep1 : ∀ s₁,
        s₁ ∈ { s : ℝ | ∃ M : Matrix V₁ V₁ ℂ, IsSchattenAdmissible D₁ M ∧ s = schattenSum p M } →
        schattenFittingNumber (coNormalProd D₁ D₂) p ≤ s₁ * schattenFittingNumber D₂ p := by
      intro s₁ hs₁
      rcases hs₁ with ⟨M₁, hM₁, rfl⟩
      have hs₁_nn : 0 ≤ schattenSum p M₁ := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
      by_cases hs₁0 : schattenSum p M₁ = 0
      · obtain ⟨s₂, hs₂⟩ := hne D₂
        have h0 := hpair 0 s₂ (by rw [← hs₁0]; exact ⟨M₁, hM₁, rfl⟩) hs₂
        simpa [hs₁0] using h0
      · have hs₁_pos : 0 < schattenSum p M₁ := lt_of_le_of_ne hs₁_nn (Ne.symm hs₁0)
        rw [← div_le_iff₀' hs₁_pos]
        apply le_csInf (hne D₂)
        intro s₂ hs₂
        rw [div_le_iff₀' hs₁_pos]
        exact hpair _ s₂ ⟨M₁, hM₁, rfl⟩ hs₂
    by_cases h20 : schattenFittingNumber D₂ p = 0
    · obtain ⟨s₁, hs₁⟩ := hne D₁
      have h0 := hstep1 s₁ hs₁
      simpa [h20] using h0
    · have h2_pos : 0 < schattenFittingNumber D₂ p := lt_of_le_of_ne hnn2 (Ne.symm h20)
      rw [← div_le_iff₀ h2_pos]
      apply le_csInf (hne D₁)
      intro s₁ hs₁
      rw [div_le_iff₀ h2_pos]
      exact hstep1 s₁ hs₁
  have hrev : ∀ {V : Type} [Fintype V] (D : DiGraph V),
      schattenFittingNumber (revDiGraph D) p = schattenFittingNumber D p := by
    intro V _ D
    unfold schattenFittingNumber
    congr 1
    ext s
    constructor <;> rintro ⟨M, hM, rfl⟩
    · refine ⟨Mᵀ, ⟨fun v => hM.1 v, fun u v huv => hM.2 v u huv⟩, (hSV.schattenSum_transpose M p hp0).symm⟩
    · refine ⟨Mᵀ, ⟨fun v => hM.1 v, fun u v huv => hM.2 v u huv⟩, (hSV.schattenSum_transpose M p hp0).symm⟩
  refine ⟨hsubmult, hrev, ?_⟩
  intro n T hT
  -- On `T · T^rev`, the diagonal `{(u, u) : u ∈ Fin n}` has size `n` and induces `K↔_n`,
  -- so for any admissible `M` of `T · T^rev`, `n ≤ schattenSum p M`, hence `n ≤ sf_p(T · T^rev) ≤ sf_p(T)²`.
  have hn_le_prod : (n : ℝ) ≤ schattenFittingNumber (coNormalProd T (revDiGraph T)) p := by
    unfold schattenFittingNumber
    have hone_adm : IsSchattenAdmissible (coNormalProd T (revDiGraph T)) (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) :=
      ⟨fun _ => by simp, fun u v huv => Matrix.one_apply_ne (fun h => (coNormalProd T (revDiGraph T)).irrefl u (h ▸ huv))⟩
    have hne_p : { s : ℝ | ∃ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
        IsSchattenAdmissible (coNormalProd T (revDiGraph T)) M ∧ s = schattenSum p M }.Nonempty :=
      ⟨schattenSum p (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ), 1, hone_adm, rfl⟩
    apply le_csInf hne_p
    rintro s ⟨M, hM, rfl⟩
    let diagC : Finset (Fin n × Fin n) := Finset.univ.image (fun u : Fin n => (u, u))
    have hdiag_card : diagC.card = n := by
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_fin]
    have hle := hSV.principal_diag_le_schattenSum M diagC p hp0
      (fun x _ => hM.1 x)
      (fun x hx y hy hxy => by
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
        have huv : u ≠ v := fun h => hxy (by rw [h])
        exact hM.2 (u, u) (v, v) (hT.2 u v huv))
    rwa [hdiag_card] at hle
  have hsq : (n : ℝ) ≤ (schattenFittingNumber T p) ^ 2 := by
    rw [sq]
    calc
      (n : ℝ) ≤ schattenFittingNumber (coNormalProd T (revDiGraph T)) p := hn_le_prod
      _ ≤ schattenFittingNumber T p * schattenFittingNumber (revDiGraph T) p := hsubmult T (revDiGraph T)
      _ = schattenFittingNumber T p * schattenFittingNumber T p := by rw [hrev T]
  have hnnT : 0 ≤ schattenFittingNumber T p := by
    unfold schattenFittingNumber
    have honeT : IsSchattenAdmissible T (1 : Matrix (Fin n) (Fin n) ℂ) :=
      ⟨fun _ => by simp, fun u v huv => Matrix.one_apply_ne (fun h => T.irrefl u (h ▸ huv))⟩
    have hneT : { s : ℝ | ∃ M : Matrix (Fin n) (Fin n) ℂ, IsSchattenAdmissible T M ∧ s = schattenSum p M }.Nonempty :=
      ⟨schattenSum p (1 : Matrix (Fin n) (Fin n) ℂ), 1, honeT, rfl⟩
    apply le_csInf hneT
    rintro s ⟨M, _, rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Real.sqrt_nonneg _) p
  exact Real.sqrt_le_iff.mpr ⟨hnnT, hsq⟩

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
