import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem1LocalActual
import InfoTheory.PaperProofs.PauliHashingGapSupport.SharpnessBridge

/-!
# Theorem 2: Exact Local-Comparison Exponent on Actual Suprema (BB84 & General Pauli)

Closes Handover Item 3:
- Defines `localGapSup p` as the actual supremum of `D_E - D_B` over all finite references
  `m > 0` and all bipartite states `ρ : DensityMatrix (2 * m)`, and `localGapSupSepQubit p`
  restricted to separable two-qubit states (`m = 2`).
- Proves `relEntropyNat_nonneg` (Klein's inequality) and discharges `hupper` from Item 1
  (`theorem1_local_bb84_actual`, `theorem1_local_genPauli_actual`).
- Proves `theorem2_bb84_actual` (exponent `-1/4`) and `theorem2_concrete_general`
  (exponent `-1 / (4 * (1 - min_k u_k))` for fixed strictly positive proportions `u_k > 0`),
  both for `localGapSup` and for `localGapSupSepQubit`.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Klein's inequality (`relEntropyNat V W ≥ 0`) -/

/-- Unconditional Klein's inequality: for any density matrices `V ≥ 0`, `W > 0` with `Tr V = Tr W`,
`0 ≤ relEntropyNat V W`. -/
theorem relEntropyNat_nonneg {d : ℕ} {V W : Matrix (Fin d) (Fin d) ℂ}
    (hV : V.PosSemidef) (hW : W.PosDef) (hTr : V.trace = W.trace) :
    0 ≤ relEntropyNat V W := by
  have hVH := hV.isHermitian
  have hWH := hW.isHermitian
  let UV : Matrix (Fin d) (Fin d) ℂ := hVH.eigenvectorUnitary
  let UW : Matrix (Fin d) (Fin d) ℂ := hWH.eigenvectorUnitary
  have hUV_U : UV * UVᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hVH.eigenvectorUnitary.2
  have hUW_U : UW * UWᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hWH.eigenvectorUnitary.2
  have hUV_U' : UVᴴ * UV = 1 := Matrix.mem_unitaryGroup_iff'.mp hVH.eigenvectorUnitary.2
  have hUW_U' : UWᴴ * UW = 1 := Matrix.mem_unitaryGroup_iff'.mp hWH.eigenvectorUnitary.2
  let Q : Matrix (Fin d) (Fin d) ℂ := UWᴴ * UV
  have hQ_row : ∀ j : Fin d, ∑ i : Fin d, Complex.normSq (Q j i) = 1 := by
    intro j
    have hQQ : Q * Qᴴ = 1 := by
      dsimp [Q]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc UWᴴ * UV * (UVᴴ * UW) = UWᴴ * (UV * UVᴴ) * UW := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUV_U, Matrix.mul_one, hUW_U']
    have hjj := congrArg Complex.re (congrFun (congrFun hQQ j) j)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hjj
    rw [← hjj]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hQ_col : ∀ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) = 1 := by
    intro i
    have hQQ : Qᴴ * Q = 1 := by
      dsimp [Q]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc UVᴴ * UW * (UWᴴ * UV) = UVᴴ * (UW * UWᴴ) * UV := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hUW_U, Matrix.mul_one, hUV_U']
    have hii := congrArg Complex.re (congrFun (congrFun hQQ i) i)
    rw [Matrix.mul_apply, Complex.re_sum, Matrix.one_apply_eq, Complex.one_re] at hii
    rw [← hii]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re]
  have hVspec : V = UV * Matrix.diagonal (fun i => (hVH.eigenvalues i : ℂ)) * UVᴴ := by
    have h := hVH.spectral_theorem
    simpa [UV, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  have hdiag_V : ∀ j : Fin d,
      ((UWᴴ * V * UW) j j).re = ∑ i : Fin d, Complex.normSq (Q j i) * hVH.eigenvalues i := by
    intro j
    have hconj : UWᴴ * V * UW = Q * Matrix.diagonal (fun i => (hVH.eigenvalues i : ℂ)) * Qᴴ := by
      conv_lhs => rw [hVspec]
      dsimp [Q]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp [Matrix.mul_assoc]
    rw [hconj, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
    calc (Q j i * (hVH.eigenvalues i : ℂ) * (starRingEnd ℂ) (Q j i)).re
        = (((Q j i * (starRingEnd ℂ) (Q j i)) * (hVH.eigenvalues i : ℂ))).re := by ring_nf
      _ = Complex.normSq (Q j i) * hVH.eigenvalues i := by
          rw [Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  unfold relEntropyNat
  rw [dite_eq_left hWH, vnEntropyNat_eq_sum_eigenvalues hVH hV.eigenvalues_nonneg]
  change 0 ≤ -(∑ i : Fin d, -(hVH.eigenvalues i * Real.log (hVH.eigenvalues i))) -
    ∑ j : Fin d, ((UWᴴ * V * UW) j j).re * Real.log (hWH.eigenvalues j)
  simp_rw [hdiag_V]
  -- Rewrite -∑_i (-λ_i ln λ_i) - ∑_j (∑_i |Q_{ji}|^2 λ_i) ln w_j = ∑_{i,j} |Q_{ji}|^2 λ_i (ln λ_i - ln w_j)
  have hsum_eq :
      -(∑ i : Fin d, -(hVH.eigenvalues i * Real.log (hVH.eigenvalues i))) -
      ∑ j : Fin d, (∑ i : Fin d, Complex.normSq (Q j i) * hVH.eigenvalues i) *
        Real.log (hWH.eigenvalues j) =
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) *
        (hVH.eigenvalues i * Real.log (hVH.eigenvalues i) -
         hVH.eigenvalues i * Real.log (hWH.eigenvalues j)) := by
    rw [Finset.sum_neg_distrib, neg_neg]
    have h1 : ∑ i : Fin d, hVH.eigenvalues i * Real.log (hVH.eigenvalues i) =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) *
          (hVH.eigenvalues i * Real.log (hVH.eigenvalues i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hQ_col i, one_mul]
    have h2 : ∑ j : Fin d, (∑ i : Fin d, Complex.normSq (Q j i) * hVH.eigenvalues i) *
          Real.log (hWH.eigenvalues j) =
        ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) *
          (hVH.eigenvalues i * Real.log (hWH.eigenvalues j)) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_eq]
  -- Each term ≥ |Q_{ji}|^2 (λ_i - w_j), and ∑_{i,j} |Q_{ji}|^2 (λ_i - w_j) = Tr V - Tr W = 0!
  have hterm : ∀ i j : Fin d,
      Complex.normSq (Q j i) * (hVH.eigenvalues i - hWH.eigenvalues j) ≤
      Complex.normSq (Q j i) *
        (hVH.eigenvalues i * Real.log (hVH.eigenvalues i) -
         hVH.eigenvalues i * Real.log (hWH.eigenvalues j)) := by
    intro i j
    refine mul_le_mul_of_nonneg_left ?_ (Complex.normSq_nonneg _)
    have hwj : 0 < hWH.eigenvalues j := hW.eigenvalues_pos j
    have hvi : 0 ≤ hVH.eigenvalues i := hV.eigenvalues_nonneg i
    by_cases h0 : hVH.eigenvalues i = 0
    · rw [h0]; simp; linarith
    · have hvpos : 0 < hVH.eigenvalues i := lt_of_le_of_ne hvi (Ne.symm h0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hwj hvpos)
      rw [Real.log_div hwj.ne' hvpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hvpos.le
      have hcancel : hVH.eigenvalues i * (hWH.eigenvalues j / hVH.eigenvalues i - 1) =
          hWH.eigenvalues j - hVH.eigenvalues i := by field_simp [hvpos.ne']
      linarith
  have hzero : ∑ i : Fin d, ∑ j : Fin d,
      Complex.normSq (Q j i) * (hVH.eigenvalues i - hWH.eigenvalues j) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) * hVH.eigenvalues i =
        ∑ i : Fin d, hVH.eigenvalues i := by
      refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hQ_col i, one_mul]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) * hWH.eigenvalues j =
        ∑ j : Fin d, hWH.eigenvalues j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hQ_row j, one_mul]
    rw [h1, h2]
    have hWspec : W = UW * Matrix.diagonal (fun j => (hWH.eigenvalues j : ℂ)) * UWᴴ := by
      have h := hWH.spectral_theorem
      simpa [UW, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have htrV : (∑ i : Fin d, (hVH.eigenvalues i : ℂ)) = V.trace := by
      rw [← Matrix.trace_diagonal]
      conv_rhs => rw [hVspec]
      rw [Matrix.trace_mul_cycle, hUV_U', Matrix.one_mul]
    have htrW : (∑ j : Fin d, (hWH.eigenvalues j : ℂ)) = W.trace := by
      rw [← Matrix.trace_diagonal]
      conv_rhs => rw [hWspec]
      rw [Matrix.trace_mul_cycle, hUW_U', Matrix.one_mul]
    have hsum_eq' : ∑ i : Fin d, hVH.eigenvalues i = ∑ j : Fin d, hWH.eigenvalues j := by
      have : ((∑ i : Fin d, hVH.eigenvalues i : ℝ) : ℂ) =
          ((∑ j : Fin d, hWH.eigenvalues j : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_sum, htrV, htrW, hTr]
      exact Complex.ofReal_injective this
    linarith
  calc (0 : ℝ) = ∑ i : Fin d, ∑ j : Fin d,
        Complex.normSq (Q j i) * (hVH.eigenvalues i - hWH.eigenvalues j) := hzero.symm
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (Q j i) *
        (hVH.eigenvalues i * Real.log (hVH.eigenvalues i) -
         hVH.eigenvalues i * Real.log (hWH.eigenvalues j)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

theorem localDivB_nonneg {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {m : ℕ} (hm : 0 < m) (ρ : DensityMatrix (2 * m)) :
    0 ≤ localDivB p m ρ := by
  rcases reduce_to_diag_pos_marginal hp_nn hm ρ with
    ⟨m', hm', ρ', s', hs'_pos, hs'_sum, hmarg', hDB, _⟩
  rw [hDB]
  unfold localDivB
  have hVB_psd : (pauliBExt p m' ρ'.mat).PosSemidef := pauliBExt_posSemidef hp_nn ρ'.posSemidef
  have hWB_pd : (kronMat maxMixed2 (partialTraceA ρ'.mat)).PosDef := by
    have hdiag : kronMat maxMixed2 (partialTraceA ρ'.mat) =
        Matrix.diagonal (fun idx : Fin (2 * m') => ((s' ⟨idx.1 % m', Nat.mod_lt _ hm'⟩ / 2 : ℝ) : ℂ)) := by
      ext r c
      simp only [hmarg', kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc; simp; ring
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m' = c.1 / m'
        · have hmod : r.1 % m' ≠ c.1 % m' := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m'
            have hc := Nat.div_add_mod c.1 m'
            rw [hdiv, hmod] at hr; linarith
          have hfin : (⟨r.1 % m', Nat.mod_lt _ hm'⟩ : Fin m') ≠ ⟨c.1 % m', Nat.mod_lt _ hm'⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
              ⟨c.1 / m', Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro idx; rw [Complex.lt_def]; exact ⟨half_pos (hs'_pos _), rfl⟩
  have hTr : (pauliBExt p m' ρ'.mat).trace = (kronMat maxMixed2 (partialTraceA ρ'.mat)).trace := by
    have hWB_tr : (kronMat maxMixed2 (partialTraceA ρ'.mat)).trace = 1 := by
      rw [kronMat_trace, hmarg', Matrix.trace_diagonal]
      have h1 : maxMixed2.trace = 1 := by
        simp [maxMixed2, Matrix.trace, Matrix.diag]
      rw [h1, one_mul, ← Complex.ofReal_sum, hs'_sum, Complex.ofReal_one]
    have hVB_tr : (pauliBExt p m' ρ'.mat).trace = 1 := by
      unfold pauliBExt; rw [Matrix.trace_sum]
      have hterm : ∀ i : Fin 4,
          ((p i : ℂ) • (kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ) * ρ'.mat *
            kronMat (pauliMat i) (1 : Matrix (Fin m') (Fin m') ℂ))).trace = (p i : ℂ) := by
        intro i
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, kronMat_mul,
          pauliMat_mul_self, Matrix.mul_one, kronMat_one, Matrix.one_mul, ρ'.trace_one, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    rw [hVB_tr, hWB_tr]
  exact relEntropyNat_nonneg hVB_psd hWB_pd hTr

/-! ### Actual supremum `Δ(p)` and separable-qubit supremum `Δ_sep(p)` -/

/-- Exact one-site local-comparison supremum `Δ(p) = sup_{m > 0, ρ} (D_E - D_B)`. -/
def localGapSup (p : Fin 4 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
    r = localDivE p m ρ - localDivB p m ρ }

/-- One-site supremum restricted to separable states with a qubit reference (`m = 2`). -/
def localGapSupSepQubit (p : Fin 4 → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (ρ : DensityMatrix (2 * 2)), IsSeparable ρ ∧
    r = localDivE p 2 ρ - localDivB p 2 ρ }

theorem localGapSup_le_bb84 {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    (hFrenkel : FrenkelDivIntegral) :
    localGapSup (bb84Law q) ≤ theorem1U q (4 * q + q ^ 2) := by
  have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq0.le (by linarith)
  have hne : ({ r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
      r = localDivE (bb84Law q) m ρ - localDivB (bb84Law q) m ρ }).Nonempty :=
    ⟨_, 1, Nat.one_pos, maxMixedN 1, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨m, hm, ρ, rfl⟩
  have h1 := theorem1_local_bb84_actual hq0 hq1 hm ρ hFrenkel
  have hDB := localDivB_nonneg hp_nn (bb84Law_sum q) hm ρ
  nlinarith [sq_nonneg q]

theorem localGapSup_le_genPauli {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000)
    {u : Fin 3 → ℝ} (hu_nn : ∀ k, 0 ≤ u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {u_min : ℝ} (humin_le : ∀ k, u_min ≤ u k) (hFrenkel : FrenkelDivIntegral) :
    localGapSup (genPauliLaw q u) ≤ theorem1U q (4 * q * (1 - u_min) + q ^ 2) := by
  have hp_nn : ∀ i, 0 ≤ genPauliLaw q u i := genPauliLaw_nonneg hq0.le (by linarith) hu_nn
  have hne : ({ r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
      r = localDivE (genPauliLaw q u) m ρ - localDivB (genPauliLaw q u) m ρ }).Nonempty :=
    ⟨_, 1, Nat.one_pos, maxMixedN 1, rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨m, hm, ρ, rfl⟩
  have h1 := theorem1_local_genPauli_actual hq0 hq1 hu_nn hu_sum humin_le hm ρ hFrenkel
  have hDB := localDivB_nonneg hp_nn (genPauliLaw_sum hu_sum) hm ρ
  nlinarith [sq_nonneg q]

theorem localGapSupSepQubit_le_localGapSup {p : Fin 4 → ℝ} {U : ℝ}
    (hU : ∀ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
      localDivE p m ρ - localDivB p m ρ ≤ U) :
    localGapSupSepQubit p ≤ localGapSup p := by
  have hne : ({ r : ℝ | ∃ (ρ : DensityMatrix (2 * 2)), IsSeparable ρ ∧
      r = localDivE p 2 ρ - localDivB p 2 ρ }).Nonempty :=
    ⟨_, witnessState 1 (by decide) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num),
      witnessState_isSeparable 1 (by decide) (by norm_num) (by norm_num), rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ (m : ℕ) (_ : 0 < m) (ρ : DensityMatrix (2 * m)),
      r = localDivE p m ρ - localDivB p m ρ } := by
    refine ⟨U, ?_⟩; rintro r ⟨m, hm, ρ, rfl⟩; exact hU m hm ρ
  refine csSup_le hne ?_
  rintro r ⟨ρ, _, rfl⟩
  exact le_csSup hbdd ⟨2, by norm_num, ρ, rfl⟩

/-! ### Connecting `witnessState` to `localDivE` and `localDivB` -/

/-- `localDivE p 2 (witnessState k) - localDivB p 2 (witnessState k)` equals the
`SharpnessBridge.lean` witness gap (via the `(E, R) ↔ (R, E)` swap unitary on `Fin 8`). -/
theorem witnessState_localDiv_sub_eq (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (k : Fin 4) (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    localDivE p 2 (witnessState k hk ht0 ht1) - localDivB p 2 (witnessState k hk ht0 ht1) =
    relEntropyNat (witnessEnvOut p k t)
      (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ)))) -
    relEntropyNat (pauliExt p 2 (witnessMat k t))
      (kronMat (maxMixedN 1).mat (witnessMarginal t)) := by
  have hB : localDivB p 2 (witnessState k hk ht0 ht1) =
      relEntropyNat (pauliExt p 2 (witnessMat k t))
        (kronMat (maxMixedN 1).mat (witnessMarginal t)) := by
    unfold localDivB
    have h1 : (witnessState k hk ht0 ht1).mat = witnessMat k t := rfl
    have h2 : pauliBExt p 2 (witnessMat k t) = pauliExt p 2 (witnessMat k t) := rfl
    have h3 : maxMixed2 = (maxMixedN 1).mat := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [maxMixed2, maxMixedN, Matrix.one_apply]
    rw [h1, h2, h3, witnessMat_partialTraceA k hk t]
  have hE : localDivE p 2 (witnessState k hk ht0 ht1) =
      relEntropyNat (witnessEnvOut p k t)
        (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ)))) := by
    unfold localDivE
    have h1 : (witnessState k hk ht0 ht1).mat = witnessMat k t := rfl
    rw [h1, witnessMat_partialTraceA k hk t]
    -- Define the 8×8 swap permutation matrix P: P (r*4 + i) (i*2 + r) = 1.
    let swapIdx : Fin 8 → Fin 8 := fun idx => ⟨(idx.1 % 4) * 2 + idx.1 / 4, by omega⟩
    let swapInv : Fin 8 → Fin 8 := fun idx => ⟨(idx.1 % 2) * 4 + idx.1 / 2, by omega⟩
    have hswap_lr : ∀ x : Fin 8, swapInv (swapIdx x) = x := by intro x; fin_cases x <;> decide
    have hswap_rl : ∀ x : Fin 8, swapIdx (swapInv x) = x := by intro x; fin_cases x <;> decide
    let P : Matrix (Fin 8) (Fin 8) ℂ := Matrix.of fun a b => if b = swapIdx a then 1 else 0
    have hPU : Pᴴ * P = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (swapInv a)]
      · simp [hswap_rl, eq_comm]
      · intro x _ hx
        have hne : a ≠ swapIdx x := fun h => hx (by rw [h, hswap_lr])
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_V : P * pauliEExt p 2 (witnessMat k t) * Pᴴ = witnessEnvOut p k t := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapIdx b)]
      · rw [Finset.sum_eq_single (swapIdx a)]
        · simp only [↓reduceIte, mul_one, one_mul, star_one]
          have ha_eq : a = ⟨(a.1 / 4) * 4 + a.1 % 4, by have := a.2; omega⟩ := by
            apply Fin.ext; dsimp only; omega
          have hb_eq : b = ⟨(b.1 / 4) * 4 + b.1 % 4, by have := b.2; omega⟩ := by
            apply Fin.ext; dsimp only; omega
          have hcomp := witnessEnvOut_eq_compChannel p hp_nn k hk ht0 ht1
            ⟨a.1 / 4, by omega⟩ ⟨b.1 / 4, by omega⟩ ⟨a.1 % 4, by omega⟩ ⟨b.1 % 4, by omega⟩
          dsimp only at hcomp
          rw [← ha_eq, ← hb_eq] at hcomp
          rw [hcomp]
          unfold pauliEExt; simp only [Matrix.of_apply, swapIdx]
          have hda : ((a.1 % 4) * 2 + a.1 / 4) / 2 = a.1 % 4 := by omega
          have hma : ((a.1 % 4) * 2 + a.1 / 4) % 2 = a.1 / 4 := by omega
          have hdb : ((b.1 % 4) * 2 + b.1 / 4) / 2 = b.1 % 4 := by omega
          have hmb : ((b.1 % 4) * 2 + b.1 / 4) % 2 = b.1 / 4 := by omega
          simp only [hda, hma, hdb, hmb]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hP_W : P * kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (witnessMarginal t) * Pᴴ =
        kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ))) := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
      rw [Finset.sum_eq_single (swapIdx b)]
      · rw [Finset.sum_eq_single (swapIdx a)]
        · simp only [↓reduceIte, mul_one, one_mul, star_one, kronMat, Matrix.of_apply, swapIdx]
          have hda : ((a.1 % 4) * 2 + a.1 / 4) / 2 = a.1 % 4 := by omega
          have hma : ((a.1 % 4) * 2 + a.1 / 4) % 2 = a.1 / 4 := by omega
          have hdb : ((b.1 % 4) * 2 + b.1 / 4) / 2 = b.1 % 4 := by omega
          have hmb : ((b.1 % 4) * 2 + b.1 / 4) % 2 = b.1 / 4 := by omega
          simp only [hda, hma, hdb, hmb]; ring
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hWH : (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (witnessMarginal t)).IsHermitian := by
      refine kronMat_isHermitian (by ext i j; by_cases h : i = j <;> simp [h, Matrix.conjTranspose_apply, Ne.symm]) ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [witnessMarginal, Matrix.conjTranspose_apply]
    rw [← hP_V, ← hP_W, relEntropyNat_unitary_conj P _ _ hPU hWH]
  rw [hB, hE]

/-! ### Theorem 2 for BB84 and General Pauli (actual suprema, no `hupper`) -/

/-- **Theorem 2 (BB84, actual suprema)**: both `localGapSup (bb84Law q)` and
`localGapSupSepQubit (bb84Law q)` satisfy `lim_{q ↓ 0} q ln Δ(q) / ln(1/q) = -1/4`. -/
theorem theorem2_bb84_actual (hFrenkel : FrenkelDivIntegral) :
    Tendsto (fun q => q * Real.log (localGapSup (bb84Law q)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) ∧
    Tendsto (fun q => q * Real.log (localGapSupSepQubit (bb84Law q)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) := by
  have hup_full : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      localGapSup (bb84Law q) ≤ theorem1U q (4 * 1 * q + q ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq
    simpa using localGapSup_le_bb84 hq.1 hq.2.le hFrenkel
  have hup_sep : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      localGapSupSepQubit (bb84Law q) ≤ theorem1U q (4 * 1 * q + q ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq
    have hle : localGapSupSepQubit (bb84Law q) ≤ localGapSup (bb84Law q) :=
      localGapSupSepQubit_le_localGapSup fun m hm ρ => by
        have h1 := theorem1_local_bb84_actual hq.1 hq.2.le hm ρ hFrenkel
        have h2 := localDivB_nonneg (bb84Law_nonneg hq.1.le (by linarith [hq.2])) (bb84Law_sum q) hm ρ
        nlinarith [sq_nonneg q]
    exact hle.trans (by simpa using localGapSup_le_bb84 hq.1 hq.2.le hFrenkel)
  have hsep_low : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2),
        relEntropyNat (witnessEnvOut (bb84Law q) 1 t)
          (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (bb84Law q i : ℂ)))) -
        relEntropyNat (pauliExt (bb84Law q) 2 (witnessMat 1 t))
          (kronMat (maxMixedN 1).mat (witnessMarginal t)) ≤ localGapSupSepQubit (bb84Law q) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq t ht0 ht1
    have hp_nn : ∀ i, 0 ≤ bb84Law q i := bb84Law_nonneg hq.1.le (by linarith [hq.2])
    rw [← witnessState_localDiv_sub_eq (bb84Law q) hp_nn 1 (by decide) ht0.le (by linarith)]
    have hbdd : BddAbove { r : ℝ | ∃ (ρ : DensityMatrix (2 * 2)), IsSeparable ρ ∧
        r = localDivE (bb84Law q) 2 ρ - localDivB (bb84Law q) 2 ρ } := by
      refine ⟨theorem1U q (4 * q + q ^ 2), ?_⟩
      rintro r ⟨ρ, _, rfl⟩
      have h1 := theorem1_local_bb84_actual hq.1 hq.2.le (by norm_num) ρ hFrenkel
      have h2 := localDivB_nonneg hp_nn (bb84Law_sum q) (by norm_num) ρ
      nlinarith [sq_nonneg q]
    exact le_csSup hbdd ⟨witnessState 1 (by decide) ht0.le (by linarith),
      witnessState_isSeparable 1 (by decide) ht0.le (by linarith), rfl⟩
  have hfull_low : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2),
        relEntropyNat (witnessEnvOut (bb84Law q) 1 t)
          (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (bb84Law q i : ℂ)))) -
        relEntropyNat (pauliExt (bb84Law q) 2 (witnessMat 1 t))
          (kronMat (maxMixedN 1).mat (witnessMarginal t)) ≤ localGapSup (bb84Law q) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000), hsep_low] with q hq hlow t ht0 ht1
    have hle : localGapSupSepQubit (bb84Law q) ≤ localGapSup (bb84Law q) :=
      localGapSupSepQubit_le_localGapSup fun m hm ρ => by
        have h1 := theorem1_local_bb84_actual hq.1 hq.2.le hm ρ hFrenkel
        have h2 := localDivB_nonneg (bb84Law_nonneg hq.1.le (by linarith [hq.2])) (bb84Law_sum q) hm ρ
        nlinarith [sq_nonneg q]
    exact (hlow t ht0 ht1).trans hle
  exact ⟨theorem2_concrete_bb84 (fun q => localGapSup (bb84Law q)) hup_full hfull_low,
         theorem2_concrete_bb84 (fun q => localGapSupSepQubit (bb84Law q)) hup_sep hsep_low⟩

/-- **Theorem 2 (General Pauli with fixed strictly positive proportions `u_k > 0`)**:
let `k₀ : Fin 3` minimize `u` and `κ = 1 / (4 * (1 - u k₀))`. Then both
`localGapSup (genPauliLaw q u)` and `localGapSupSepQubit (genPauliLaw q u)` satisfy
`lim_{q ↓ 0} q ln Δ(q) / ln(1/q) = -κ`. -/
theorem theorem2_concrete_general {u : Fin 3 → ℝ}
    (hu_pos : ∀ k : Fin 3, 0 < u k) (hu_sum : ∑ k : Fin 3, u k = 1)
    {k0 : Fin 3} (hk0_min : ∀ k : Fin 3, u k0 ≤ u k)
    (hFrenkel : FrenkelDivIntegral) :
    let κ := 1 / (4 * (1 - u k0))
    Tendsto (fun q => q * Real.log (localGapSup (genPauliLaw q u)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-κ)) ∧
    Tendsto (fun q => q * Real.log (localGapSupSepQubit (genPauliLaw q u)) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-κ)) := by
  intro κ
  have hu_nn : ∀ k, 0 ≤ u k := fun k => (hu_pos k).le
  have h1u_pos : 0 < 1 - u k0 := by
    have hsum3 : u 0 + u 1 + u 2 = 1 := by simpa [Fin.sum_univ_three] using hu_sum
    have hk0_cases : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by fin_cases k0 <;> simp
    rcases hk0_cases with rfl | rfl | rfl <;> linarith [hu_pos 0, hu_pos 1, hu_pos 2]
  let c : ℝ := 1 - u k0
  let z : ℝ → ℝ := fun q => 1 - pauliMultiplier (genPauliLaw q u) k0.succ ^ 2
  let D' : ℝ → ℝ := fun q => klDivNat (fun i => genPauliLaw q u (pauliXor i k0.succ)) (genPauliLaw q u)
  -- z(q) / q → 4 * c
  have hz_lim : Tendsto (fun q => z q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * c)) := by
    have heq : (fun q => z q / q) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun q => 4 * c - 4 * c ^ 2 * q) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
      dsimp [z, c]
      rw [pauliMultiplier_gen k0]
      field_simp [hq0]; ring
    rw [tendsto_congr' heq]
    have hcont : Continuous (fun q : ℝ => 4 * c - 4 * c ^ 2 * q) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  -- D'(q) / ln(1/q) → 1
  have hD_lim : Tendsto (fun q => D' q / Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    -- D'(q) = (1 - q) ln((1 - q) / (q u_{k0})) + q u_{k0} ln(q u_{k0} / (1 - q)) + q * C_rest
    -- where C_rest is constant in q!
    have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    -- Express D'(q) explicitly for 0 < q < 1/2 by fin_cases k0:
    -- In all three cases k0 ∈ {0, 1, 2}, the other two nonidentity indices swap with each other!
    have hD_form : ∃ C_rest : ℝ, ∀ q : ℝ, 0 < q → q < 1 / 2 →
        D' q = (1 - q - q * u k0) * Real.log ((1 - q) / (q * u k0)) + q * C_rest := by
      -- For k0 = 0 (X): 0↔1, 2↔3 (Z↔Y). For k0 = 1 (Z): 0↔2, 1↔3 (X↔Y). For k0 = 2 (Y): 0↔3, 1↔2 (X↔Z).
      have hswap_other : ∀ (a b : Fin 3) (q : ℝ), 0 < q →
          q * u a * Real.log ((q * u a) / (q * u b)) + q * u b * Real.log ((q * u b) / (q * u a)) =
          q * (u a * Real.log (u a / u b) + u b * Real.log (u b / u a)) := by
        intro a b q hq0
        rw [mul_div_mul_left _ _ hq0.ne', mul_div_mul_left _ _ hq0.ne']; ring
      have hk0_cases : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by fin_cases k0 <;> simp
      rcases hk0_cases with rfl | rfl | rfl
      · refine ⟨u 1 * Real.log (u 1 / u 2) + u 2 * Real.log (u 2 / u 1), fun q hq0 hq1 => ?_⟩
        unfold D' klDivNat
        rw [Fin.sum_univ_four]
        simp only [show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
          show pauliXor 0 1 = 1 from rfl, show pauliXor 1 1 = 0 from rfl,
          show pauliXor 2 1 = 3 from rfl, show pauliXor 3 1 = 2 from rfl, genPauliLaw]
        have hinv_log : Real.log (q * u 0 / (1 - q)) = -Real.log ((1 - q) / (q * u 0)) := by
          rw [← Real.log_inv, inv_div]
        have hrest := hswap_other 1 2 q hq0
        have h01 : (q * u 0) * Real.log ((q * u 0) / (1 - q)) =
            -(q * u 0) * Real.log ((1 - q) / (q * u 0)) := by rw [hinv_log]; ring
        linarith
      · refine ⟨u 0 * Real.log (u 0 / u 2) + u 2 * Real.log (u 2 / u 0), fun q hq0 hq1 => ?_⟩
        unfold D' klDivNat
        rw [Fin.sum_univ_four]
        simp only [show (1 : Fin 3).succ = (2 : Fin 4) from rfl,
          show pauliXor 0 2 = 2 from rfl, show pauliXor 1 2 = 3 from rfl,
          show pauliXor 2 2 = 0 from rfl, show pauliXor 3 2 = 1 from rfl, genPauliLaw]
        have hinv_log : Real.log (q * u 1 / (1 - q)) = -Real.log ((1 - q) / (q * u 1)) := by
          rw [← Real.log_inv, inv_div]
        have hrest := hswap_other 0 2 q hq0
        have h01 : (q * u 1) * Real.log ((q * u 1) / (1 - q)) =
            -(q * u 1) * Real.log ((1 - q) / (q * u 1)) := by rw [hinv_log]; ring
        linarith
      · refine ⟨u 0 * Real.log (u 0 / u 1) + u 1 * Real.log (u 1 / u 0), fun q hq0 hq1 => ?_⟩
        unfold D' klDivNat
        rw [Fin.sum_univ_four]
        simp only [show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
          show pauliXor 0 3 = 3 from rfl, show pauliXor 1 3 = 2 from rfl,
          show pauliXor 2 3 = 1 from rfl, show pauliXor 3 3 = 0 from rfl, genPauliLaw]
        have hinv_log : Real.log (q * u 2 / (1 - q)) = -Real.log ((1 - q) / (q * u 2)) := by
          rw [← Real.log_inv, inv_div]
        have hrest := hswap_other 0 1 q hq0
        have h01 : (q * u 2) * Real.log ((q * u 2) / (1 - q)) =
            -(q * u 2) * Real.log ((1 - q) / (q * u 2)) := by rw [hinv_log]; ring
        linarith
    rcases hD_form with ⟨C_rest, hD_eq⟩
    have hcoeff : Tendsto (fun q : ℝ => 1 - q - q * u k0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcont : Continuous (fun q : ℝ => 1 - q - q * u k0) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlog_shift : Tendsto (fun q : ℝ => Real.log ((1 - q) / u k0) / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hnum : Tendsto (fun q : ℝ => Real.log ((1 - q) / u k0))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 / u k0))) := by
        have hinner : Tendsto (fun q : ℝ => (1 - q) / u k0)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / u k0)) := by
          have hcont : Continuous (fun q : ℝ => (1 - q) / u k0) := by fun_prop
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact (Real.continuousAt_log (div_pos one_pos (hu_pos k0)).ne').tendsto.comp hinner
      exact hnum.div_atTop hlog_top
    have hrest_zero : Tendsto (fun q : ℝ => q * C_rest / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hnum : Tendsto (fun q : ℝ => q * C_rest) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : Continuous (fun q : ℝ => q * C_rest) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      exact hnum.div_atTop hlog_top
    have hlim : Tendsto (fun q : ℝ => (1 - q - q * u k0) * (1 + Real.log ((1 - q) / u k0) / Real.log (1 / q)) +
        q * C_rest / Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (hcoeff.mul (tendsto_const_nhds.add hlog_shift)).add hrest_zero
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hlog_top.eventually_gt_atTop 1] with q hq hq12 hlog1
    have hq0 : 0 < q := hq12.1
    have h1q : 0 < 1 - q := by linarith [hq12.2]
    have hlog_ne : Real.log (1 / q) ≠ 0 := by linarith
    rw [hD_eq q hq0 hq12.2]
    have hlog_split : Real.log ((1 - q) / (q * u k0)) =
        Real.log (1 / q) + Real.log ((1 - q) / u k0) := by
      rw [show (1 - q) / (q * u k0) = (1 / q) * ((1 - q) / u k0) by ring,
        Real.log_mul (by positivity) (div_pos h1q (hu_pos k0)).ne']
    rw [hlog_split]
    field_simp [hlog_ne]
  -- Apply theorem2_sharp_local_limit with Δ_lo = localGapSupSepQubit, Δ_hi = localGapSup!
  have hle_ev : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      localGapSupSepQubit (genPauliLaw q u) ≤ localGapSup (genPauliLaw q u) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq
    exact localGapSupSepQubit_le_localGapSup fun m hm ρ => by
      have h1 := theorem1_local_genPauli_actual hq.1 hq.2.le hu_nn hu_sum hk0_min hm ρ hFrenkel
      have h2 := localDivB_nonneg (genPauliLaw_nonneg hq.1.le (by linarith [hq.2]) hu_nn)
        (genPauliLaw_sum hu_sum) hm ρ
      nlinarith [sq_nonneg q]
  have hup_ev : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      localGapSup (genPauliLaw q u) ≤ theorem1U q (4 * c * q + q ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq
    have h := localGapSup_le_genPauli hq.1 hq.2.le hu_nn hu_sum hk0_min hFrenkel
    have hrew : 4 * q * (1 - u k0) + q ^ 2 = 4 * c * q + q ^ 2 := by dsimp [c]; ring
    rwa [hrew] at h
  have hobs_ev : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ t : ℝ, 0 < t → t < 1 / 2 →
        t * (1 - t) * z q * Real.log (1 / t) - t * D' q ≤ localGapSupSepQubit (genPauliLaw q u) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 1000)] with q hq t ht0 ht1
    have hp_pos : ∀ i : Fin 4, 0 < genPauliLaw q u i := by
      intro i; fin_cases i
      · simp [genPauliLaw]; linarith [hq.2]
      · simp [genPauliLaw]; exact mul_pos hq.1 (hu_pos 0)
      · simp [genPauliLaw]; exact mul_pos hq.1 (hu_pos 1)
      · simp [genPauliLaw]; exact mul_pos hq.1 (hu_pos 2)
    have hlam_lt : |pauliMultiplier (genPauliLaw q u) k0.succ| < 1 := by
      rw [pauliMultiplier_gen k0, abs_lt]
      have h1 : 0 < 2 * q * (1 - u k0) := by nlinarith [hq.1, h1u_pos]
      have h2 : 2 * q * (1 - u k0) < 2 := by nlinarith [hq.2, hu_pos k0]
      exact ⟨by linarith, by linarith⟩
    have hgap := witnessState_localGap_ge (genPauliLaw q u) hp_pos (genPauliLaw_sum hu_sum)
      k0.succ (Fin.succ_ne_zero k0) ht0 ht1 hlam_lt
    dsimp only at hgap
    rw [← witnessState_localDiv_sub_eq (genPauliLaw q u) (fun i => (hp_pos i).le)
      k0.succ (Fin.succ_ne_zero k0) ht0.le (by linarith)] at hgap
    have hbdd : BddAbove { r : ℝ | ∃ (ρ : DensityMatrix (2 * 2)), IsSeparable ρ ∧
        r = localDivE (genPauliLaw q u) 2 ρ - localDivB (genPauliLaw q u) 2 ρ } := by
      refine ⟨theorem1U q (4 * q * (1 - u k0) + q ^ 2), ?_⟩
      rintro r ⟨ρ, _, rfl⟩
      have h1 := theorem1_local_genPauli_actual hq.1 hq.2.le hu_nn hu_sum hk0_min (by norm_num) ρ hFrenkel
      have h2 := localDivB_nonneg (fun i => (hp_pos i).le) (genPauliLaw_sum hu_sum) (by norm_num) ρ
      nlinarith [sq_nonneg q]
    exact hgap.trans (le_csSup hbdd ⟨witnessState k0.succ (Fin.succ_ne_zero k0) ht0.le (by linarith),
      witnessState_isSeparable k0.succ (Fin.succ_ne_zero k0) ht0.le (by linarith), rfl⟩)
  have hmain_full := theorem2_sharp_local_limit (c := c) h1u_pos
    (fun q => localGapSup (genPauliLaw q u))
    (fun q => localGapSupSepQubit (genPauliLaw q u))
    z D' hle_ev hup_ev hobs_ev hz_lim hD_lim
  have hup_sep : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      localGapSupSepQubit (genPauliLaw q u) ≤ theorem1U q (4 * c * q + q ^ 2) :=
    hle_ev.mp (hup_ev.mono fun _ h1 h2 => h2.trans h1)
  have hmain_sep := theorem2_sharp_local_limit (c := c) h1u_pos
    (fun q => localGapSupSepQubit (genPauliLaw q u))
    (fun q => localGapSupSepQubit (genPauliLaw q u))
    z D' (Filter.Eventually.of_forall fun _ => le_rfl) hup_sep hobs_ev hz_lim hD_lim
  exact ⟨hmain_full, hmain_sep⟩

end

end InfoTheory.PaperProofs.PauliHashingGap
