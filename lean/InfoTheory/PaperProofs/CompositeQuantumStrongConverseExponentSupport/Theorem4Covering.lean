import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2UnivTest

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-!
# Definition 1 & Theorem 4: Unified Block-Covering Strong Converse Bound

Formalizes Definition 1 (`def:dcov`) and Theorem 4 (`thm:covering`) of `main.tex`:
- `dMax`: max-relative entropy `D_max(τ ‖ ρ) = inf { λ ∈ ℝ : τ ≤ e^λ ρ }` (in `EReal`).
- `BlockCover`, `lFwd`, `lBwd`, `deltaCov` (`Δ_cov(A)`), `deltaSep` (`Δ_sep(A)`).
- **Theorem 4, Part 1 (`theorem4_part1_covering_bound` & `theorem4_part1_limit`)**:
  `upperExp s r ≤ limsup_N H_N^{sand}(r) + Δ_cov(A)`, and when `d_{α, N} → d_α`,
  `H(r) ≤ lowerExp s r ≤ upperExp s r ≤ H(r) + Δ_cov(A)` with `Δ_cov(A) ≤ Δ_sep(A)`
  for tensor-stable `A`.
- **Theorem 4, Part 2 (`theorem4_part2_corollaries`)**:
  All-rate equality `lowerExp s r = upperExp s r = H(r)` for:
  (i) arbitrary curved separable hulls / `Δ_sep(A) = 0`,
  (ii) pure compound translation-invariant 1D Gibbs nulls (`N⁻¹ log M_N → 0`),
  (iii) sub-exponentially generated entangled `k`-block nulls (`N⁻¹ log M_N → 0`),
  (iv) compound faithful i.i.d. nulls over compact `S₀ ⊆ int(S(H))`.
-/

/-! ### 1. Max-Relative Entropy `dMax` and Block-Covering Defects (`def:dcov`) -/

/-- Max-relative entropy `D_max(τ ‖ ρ) = inf { λ ∈ ℝ : τ ≤ e^λ ρ }` taking values in `EReal`. -/
def dMax {D : ℕ} (τ ρ : Matrix (Fin D) (Fin D) ℂ) : EReal :=
  ⨅ (lam : ℝ) (_ : τ ≤ ((Real.exp lam : ℝ) : ℂ) • ρ), (lam : EReal)

lemma dMax_nonneg {D : ℕ} {τ ρ : Matrix (Fin D) (Fin D) ℂ}
    (hτ : τ ∈ DensitySet D) (hρ : ρ ∈ DensitySet D) : (0 : EReal) ≤ dMax τ ρ := by
  refine le_iInf₂ fun lam hle => ?_
  rw [EReal.coe_nonneg]
  have htr := trReal_mono_left Matrix.PosSemidef.one hle
  rw [trReal_smul_left, trReal_one_right, trReal_one_right, hτ.2, hρ.2, Complex.one_re, mul_one] at htr
  exact Real.one_le_exp_iff.mp htr

lemma dMax_le_of_le {D : ℕ} {τ ρ : Matrix (Fin D) (Fin D) ℂ} {lam : ℝ}
    (h : τ ≤ ((Real.exp lam : ℝ) : ℂ) • ρ) : dMax τ ρ ≤ (lam : EReal) :=
  iInf₂_le lam h

lemma dMax_self {D : ℕ} {ρ : Matrix (Fin D) (Fin D) ℂ} : dMax ρ ρ ≤ 0 :=
  dMax_le_of_le (by rw [Real.exp_zero, Complex.ofReal_one, one_smul])

set_option maxHeartbeats 800000 in
/-- Monotonicity of `sandwichedRenyiExp α · σ` under Löwner domination `ρ' ≤ e^λ τ` (`α > 1`):
`sandwichedRenyiExp α ρ' σ ≤ exp(α * λ) * sandwichedRenyiExp α τ σ`. -/
lemma sandwichedRenyiExp_mono_left_scale {D : ℕ} {α lam : ℝ} (hα : 1 < α)
    {ρ' τ σ : Matrix (Fin D) (Fin D) ℂ} (hρ' : ρ'.PosSemidef) (hτ : τ.PosSemidef)
    (hσ : σ.PosSemidef) (hle : ρ' ≤ ((Real.exp lam : ℝ) : ℂ) • τ) :
    sandwichedRenyiExp α ρ' σ ≤ ((Real.exp (α * lam) : ℝ) : EReal) * sandwichedRenyiExp α τ σ := by
  unfold sandwichedRenyiExp
  split_ifs with hsupp1 hsupp2 hsupp2
  · rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    set t : ℝ := (1 - α) / (2 * α)
    set S := matRpow σ t
    have hS_h : S.IsHermitian := matRpow_isHermitian σ t
    have hconj : S * ρ' * S ≤ ((Real.exp lam : ℝ) : ℂ) • (S * τ * S) := by
      rw [Matrix.le_iff]
      have hdiff : ((Real.exp lam : ℝ) : ℂ) • (S * τ * S) - S * ρ' * S =
          Sᴴ * (((Real.exp lam : ℝ) : ℂ) • τ - ρ') * S := by
        rw [hS_h.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hdiff]; exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same S
    have hA_psd : (S * ρ' * S).PosSemidef := by
      have := hρ'.conjTranspose_mul_mul_same S; rwa [hS_h.eq] at this
    have hB_psd : (S * τ * S).PosSemidef := by
      have := hτ.conjTranspose_mul_mul_same S; rwa [hS_h.eq] at this
    have htr_le := trace_matRpow_mono hA_psd (posSemidef_smul_real hB_psd (Real.exp_pos lam).le) hconj (by linarith)
    have hsc_pow : matRpow (((Real.exp lam : ℝ) : ℂ) • (S * τ * S)) α =
        ((Real.exp (α * lam) : ℝ) : ℂ) • matRpow (S * τ * S) α := by
      -- Prove via `matRpow_smul_pos` (for `α > 0`, `(c • B)^α = c^α • B^α`!)
      classical
      have hB_h := hB_psd.isHermitian
      -- Use `matRpow_eq_of_unitary_diag` with `U = hB_h.eigenvectorUnitary`!
      have hsc_eq : ((Real.exp lam : ℝ) : ℂ) • (S * τ * S) =
          (hB_h.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) *
            Matrix.diagonal (fun i => ((Real.exp lam * hB_h.eigenvalues i : ℝ) : ℂ)) *
            star (hB_h.eigenvectorUnitary : Matrix (Fin D) (Fin D) ℂ) := by
        have h1 := hB_h.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at h1
        conv_lhs => rw [h1]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      have hU_diag := matRpow_eq_of_unitary_diag
        (Unitary.coe_mul_star_self hB_h.eigenvectorUnitary)
        (Unitary.coe_star_mul_self hB_h.eigenvectorUnitary)
        (fun i => Real.exp lam * hB_h.eigenvalues i) hsc_eq α
      rw [hU_diag]
      simp only [matRpow, hB_h, ↓reduceDIte]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, ← Complex.ofReal_mul]
        congr 1
        by_cases h0 : hB_h.eigenvalues i ≤ 0
        · have h0' : Real.exp lam * hB_h.eigenvalues i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos lam).le h0
          rw [if_pos h0', if_pos h0, mul_zero]
        · push Not at h0
          have h0' : ¬ Real.exp lam * hB_h.eigenvalues i ≤ 0 := not_le.mpr (mul_pos (Real.exp_pos lam) h0)
          rw [if_neg h0', if_neg (not_le.mpr h0),
            Real.mul_rpow (Real.exp_pos lam).le h0.le, ← Real.exp_mul, mul_comm lam α]
      · simp [Matrix.diagonal_apply_ne _ hij]
    have htr_eq : (matRpow (((Real.exp lam : ℝ) : ℂ) • (S * τ * S)) α).trace.re =
        Real.exp (α * lam) * (matRpow (S * τ * S) α).trace.re := by
      rw [hsc_pow, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have ht_eq : -((α - 1) / α) / 2 = t := by simp only [t]; ring
    rw [ht_eq]
    change (matRpow (S * ρ' * S) α).trace.re ≤ Real.exp (α * lam) * (matRpow (S * τ * S) α).trace.re
    linarith
  · -- `SuppIncluded ρ' σ` and `¬ SuppIncluded τ σ`: RHS is `e^{α lam} * ⊤ = ⊤`!
    rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (Real.exp_pos _))]; exact le_top
  · -- `¬ SuppIncluded ρ' σ` and `SuppIncluded τ σ`: impossible since `ρ' ≤ e^lam τ`!
    exfalso; apply hsupp1
    refine ⟨hsupp2.1, ?_⟩
    set P : Matrix (Fin D) (Fin D) ℂ := matRpow σ 0
    have hP_h : P.IsHermitian := matRpow_isHermitian σ 0
    have hP_idem : P * P = P := by
      have hσ_h := hσ.isHermitian
      have hsp := matRpow_eq_of_unitary_diag
        (Unitary.coe_mul_star_self hσ_h.eigenvectorUnitary)
        (Unitary.coe_star_mul_self hσ_h.eigenvectorUnitary)
        hσ_h.eigenvalues (by simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hσ_h.spectral_theorem) 0
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hσ_h.eigenvectorUnitary
      set D0 : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun i =>
        ((if hσ_h.eigenvalues i ≤ 0 then 0 else (hσ_h.eigenvalues i) ^ (0 : ℝ) : ℝ) : ℂ)
      have hP_eq : P = U * D0 * star U := hsp
      have hD0_idem : D0 * D0 = D0 := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp only [D0, Matrix.diagonal_apply_eq]; split_ifs <;> simp
        · simp [D0, Matrix.diagonal_apply_ne _ hij]
      calc P * P = U * D0 * (star U * U) * D0 * star U := by rw [hP_eq]; simp [Matrix.mul_assoc]
        _ = U * (D0 * D0) * star U := by rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = P := by rw [hD0_idem, hP_eq]
    set Q : Matrix (Fin D) (Fin D) ℂ := 1 - P
    have hQ_h : Q.IsHermitian := Matrix.isHermitian_one.sub hP_h
    have hQP : Q * P = 0 := by simp [Q, Matrix.sub_mul, hP_idem]
    have hPQ : P * Q = 0 := by simp [Q, Matrix.mul_sub, hP_idem]
    have hQτQ : Q * τ * Q = 0 := by
      calc Q * τ * Q = Q * (P * τ * P) * Q := by rw [hsupp2.2]
        _ = (Q * P) * τ * (P * Q) := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hQP, hPQ]; simp
    have hQρQ_le : Q * ρ' * Q ≤ 0 := by
      rw [Matrix.le_iff, zero_sub]
      have hdiff : ((Real.exp lam : ℝ) : ℂ) • (Q * τ * Q) - Q * ρ' * Q =
          Qᴴ * (((Real.exp lam : ℝ) : ℂ) • τ - ρ') * Q := by
        have hlin : ∀ (M : Matrix (Fin D) (Fin D) ℂ),
            M * (((Real.exp lam : ℝ) : ℂ) • τ - ρ') * M =
            ((Real.exp lam : ℝ) : ℂ) • (M * τ * M) - M * ρ' * M := fun M => by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
        rw [hQ_h.eq, hlin Q]
      have hpsd := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same Q
      rw [← hdiff, hQτQ, smul_zero, zero_sub] at hpsd
      exact hpsd
    have hQρQ_ge : 0 ≤ Q * ρ' * Q := by
      rw [Matrix.le_iff, sub_zero]
      have := hρ'.conjTranspose_mul_mul_same Q; rwa [hQ_h.eq] at this
    have hQρQ_zero : Q * ρ' * Q = 0 := le_antisymm hQρQ_le hQρQ_ge
    -- Since `ρ' ≥ 0`, `matRpow ρ' (1/2) * matRpow ρ' (1/2) = ρ'`!
    have hsqrt_sq : matRpow ρ' (1 / 2) * matRpow ρ' (1 / 2) = ρ' := by
      have hρ_h := hρ'.isHermitian
      have hsp := matRpow_eq_of_unitary_diag
        (Unitary.coe_mul_star_self hρ_h.eigenvectorUnitary)
        (Unitary.coe_star_mul_self hρ_h.eigenvectorUnitary)
        hρ_h.eigenvalues (by simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hρ_h.spectral_theorem) (1 / 2)
      set U : Matrix (Fin D) (Fin D) ℂ := ↑hρ_h.eigenvectorUnitary
      set Dhalf : Matrix (Fin D) (Fin D) ℂ := Matrix.diagonal fun i =>
        ((if hρ_h.eigenvalues i ≤ 0 then 0 else (hρ_h.eigenvalues i) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
      have hD_sq : Dhalf * Dhalf = Matrix.diagonal fun i => ((hρ_h.eigenvalues i : ℝ) : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij; simp only [Dhalf, Matrix.diagonal_apply_eq]
          by_cases h0 : hρ_h.eigenvalues i ≤ 0
          · have heq0 : hρ_h.eigenvalues i = 0 := le_antisymm h0 (hρ'.eigenvalues_nonneg i)
            simp [h0, heq0]
          · push Not at h0
            rw [ite_eq_right_iff.mpr fun h => absurd h (not_le.mpr h0), ← Complex.ofReal_mul, ← Real.rpow_add h0]
            norm_num
        · simp [Dhalf, Matrix.diagonal_apply_ne _ hij]
      calc matRpow ρ' (1 / 2) * matRpow ρ' (1 / 2)
          = U * Dhalf * (star U * U) * Dhalf * star U := by rw [hsp]; simp [Matrix.mul_assoc]
        _ = U * (Dhalf * Dhalf) * star U := by rw [Unitary.coe_star_mul_self, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = ρ' := by
            rw [hD_sq]
            simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hρ_h.spectral_theorem.symm
    have hQρ_zero : Q * ρ' = 0 := by
      have hsqrt : (Q * matRpow ρ' (1 / 2)) * (Q * matRpow ρ' (1 / 2))ᴴ = 0 := by
        rw [Matrix.conjTranspose_mul, hQ_h.eq, (matRpow_isHermitian ρ' (1 / 2)).eq, Matrix.mul_assoc,
          ← Matrix.mul_assoc (matRpow ρ' (1 / 2)), hsqrt_sq, ← Matrix.mul_assoc, hQρQ_zero]
      have htr0 : frobNormSq (Q * matRpow ρ' (1 / 2)) = 0 := by
        set A := Q * matRpow ρ' (1 / 2)
        have h1 : (A * Aᴴ).trace = 0 := by rw [hsqrt, Matrix.trace_zero]
        have h2 : frobNormSq A = ((A * Aᴴ).trace).re := by
          simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h2, h1, Complex.zero_re]
      have hQm0 : Q * matRpow ρ' (1 / 2) = 0 := by
        ext i j
        have hsum0 : ∑ a : Fin D, ∑ b : Fin D, ‖(Q * matRpow ρ' (1 / 2)) a b‖ ^ 2 = 0 := htr0
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        have hij0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi0 j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij0)
      calc Q * ρ' = Q * (matRpow ρ' (1 / 2) * matRpow ρ' (1 / 2)) := by rw [hsqrt_sq]
        _ = (Q * matRpow ρ' (1 / 2)) * matRpow ρ' (1 / 2) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hQm0, Matrix.zero_mul]
    have hρQ_zero : ρ' * Q = 0 := by
      have := congrArg Matrix.conjTranspose hQρ_zero
      rwa [Matrix.conjTranspose_mul, hρ'.isHermitian.eq, hQ_h.eq, Matrix.conjTranspose_zero] at this
    calc P * ρ' * P = (1 - Q) * ρ' * (1 - Q) := by
          have : 1 - Q = P := sub_sub_cancel 1 P
          rw [this]
      _ = (ρ' - Q * ρ') * (1 - Q) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = ρ' * (1 - Q) := by rw [hQρ_zero, sub_zero]
      _ = ρ' - ρ' * Q := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = ρ' := by rw [hρQ_zero, sub_zero]
  · rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (Real.exp_pos _))]

lemma tendsto_log_v_n_div (c₀ : ℝ) (hc₀ : 0 ≤ c₀) :
    Filter.Tendsto (fun n₀ : ℕ => Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  set C_v : ℝ := 4 * (c₀ / Real.log 2) + 12
  have hCv_pos : 0 < C_v := by positivity
  have hdom : Filter.Tendsto (fun n₀ : ℕ => 2 * Real.sqrt (C_v * ((n₀ + 1 : ℕ) : ℝ)) / ((n₀ + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun n₀ : ℕ => Real.sqrt ((n₀ + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h0 : Filter.Tendsto (fun n₀ : ℕ => (2 * Real.sqrt C_v) * (1 / Real.sqrt ((n₀ + 1 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 2 * Real.sqrt C_v)).mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsq)
    refine h0.congr fun n₀ => ?_
    have hn_pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
    have hsq_pos : 0 < Real.sqrt ((n₀ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [Real.sqrt_mul hCv_pos.le]
    field_simp [hn_pos.ne', hsq_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · refine Eventually.of_forall fun n₀ => div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have : (1 : ℕ) ≤ v_n (n₀ + 1) c₀ := by unfold v_n; omega
    have : (1 : ℝ) ≤ (v_n (n₀ + 1) c₀ : ℝ) := Nat.one_le_cast.mpr this
    linarith
  · refine Eventually.of_forall fun n₀ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hv_le : 4 * (v_n (n₀ + 1) c₀ : ℝ) ≤ C_v * ((n₀ + 1 : ℕ) : ℝ) := by
      have hcl : (Nat.ceil (((n₀ + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) < ((n₀ + 1 : ℕ) : ℝ) * c₀ / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hc₀) (Real.log_pos one_lt_two).le)
      have hv_cast : (v_n (n₀ + 1) c₀ : ℝ) = (Nat.ceil (((n₀ + 1 : ℕ) : ℝ) * c₀ / Real.log 2) : ℝ) + 2 := by
        unfold v_n; push_cast; ring
      have hn1 : (1 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n₀)
      simp only [C_v]; rw [hv_cast]
      have h1 : 4 * (((n₀ + 1 : ℕ) : ℝ) * c₀ / Real.log 2) = 4 * (c₀ / Real.log 2) * ((n₀ + 1 : ℕ) : ℝ) := by ring
      nlinarith
    have hsq_pos : 0 < Real.sqrt (C_v * ((n₀ + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    calc Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ))
        ≤ Real.log (C_v * ((n₀ + 1 : ℕ) : ℝ)) := Real.log_le_log (by
          have : (1 : ℕ) ≤ v_n (n₀ + 1) c₀ := by unfold v_n; omega
          have : (1 : ℝ) ≤ (v_n (n₀ + 1) c₀ : ℝ) := Nat.one_le_cast.mpr this
          linarith) hv_le
      _ = 2 * Real.log (Real.sqrt (C_v * ((n₀ + 1 : ℕ) : ℝ))) := by
          rw [Real.log_sqrt (by positivity)]; ring
      _ ≤ 2 * Real.sqrt (C_v * ((n₀ + 1 : ℕ) : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos hsq_pos]

lemma sandwichedRenyiExp_reindexMat {D₁ D₂ : ℕ} (e : Fin D₁ ≃ Fin D₂) (α : ℝ)
    {ρ σ : Matrix (Fin D₁) (Fin D₁) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    sandwichedRenyiExp α (reindexMat e ρ) (reindexMat e σ) = sandwichedRenyiExp α ρ σ := by
  unfold sandwichedRenyiExp
  have hsupp : SuppIncluded (reindexMat e ρ) (reindexMat e σ) ↔ SuppIncluded ρ σ := by
    unfold SuppIncluded
    constructor
    · rintro ⟨hσne, heq⟩
      refine ⟨fun h0 => hσne (by rw [h0]; ext i j; simp [reindexMat]), ?_⟩
      rw [matRpow_reindexMat e hσ.isHermitian, ← reindexMat_mul, ← reindexMat_mul] at heq
      ext i j
      have := congrFun (congrFun heq (e i)) (e j)
      simpa [reindexMat] using this
    · rintro ⟨hσne, heq⟩
      refine ⟨fun h0 => hσne (by ext i j; have := congrFun (congrFun h0 (e i)) (e j); simpa [reindexMat] using this), ?_⟩
      rw [matRpow_reindexMat e hσ.isHermitian, ← reindexMat_mul, ← reindexMat_mul, heq]
  split_ifs with h1 h2 h2
  · dsimp only
    have hconj_h : (matRpow σ (-((α - 1) / α) / 2) * ρ * matRpow σ (-((α - 1) / α) / 2)).IsHermitian := by
      have h := hρ.conjTranspose_mul_mul_same (matRpow σ (-((α - 1) / α) / 2))
      rw [(matRpow_isHermitian σ _).eq] at h; exact h.isHermitian
    rw [matRpow_reindexMat e hσ.isHermitian, ← reindexMat_mul, ← reindexMat_mul,
      matRpow_reindexMat e hconj_h, reindexMat_trace]
  · exact absurd (hsupp.mp h1) h2
  · exact absurd (hsupp.mpr h2) h1
  · rfl

private lemma ereal_mul_le_mul_of_nonneg_left {a b c : EReal} (hbc : b ≤ c) (ha : 0 ≤ a) :
    a * b ≤ a * c := by
  induction a using EReal.rec with
  | bot => exact absurd ha (not_le.mpr (EReal.bot_lt_coe 0))
  | top =>
      by_cases hb0 : b = 0
      · subst hb0; rw [mul_zero]; exact mul_nonneg ha hbc
      · rcases lt_or_gt_of_ne hb0 with hlt | hgt
        · rw [EReal.top_mul_of_neg hlt]; exact bot_le
        · rw [EReal.top_mul_of_pos hgt, EReal.top_mul_of_pos (lt_of_lt_of_le hgt hbc)]
  | coe r =>
      have hr : 0 ≤ r := EReal.coe_nonneg.mp ha
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp
      · induction b using EReal.rec with
        | bot => rw [EReal.coe_mul_bot_of_pos hr_pos]; exact bot_le
        | top =>
            have hc : c = ⊤ := top_unique hbc
            subst hc; rfl
        | coe x =>
            induction c using EReal.rec with
            | bot => exact absurd hbc (not_le.mpr (EReal.bot_lt_coe x))
            | top => rw [EReal.coe_mul_top_of_pos hr_pos]; exact le_top
            | coe y =>
                rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
                exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp hbc) hr

/-- Product generator set `(K_blk)^{⊗ m} ⊗ K_rem` on `Fin (d ^ N)` where `m * n₀ + r₀ = N`. -/
def blockProdSet (d n₀ m r₀ : ℕ) {N : ℕ} (hN : m * n₀ + r₀ = N)
    (K_blk : Set (Matrix (Fin (d ^ n₀)) (Fin (d ^ n₀)) ℂ))
    (K_rem : Set (Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ)) :
    Set (Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ) :=
  { M | ∃ (τ_seq : Fin m → Matrix (Fin (d ^ n₀)) (Fin (d ^ n₀)) ℂ)
          (τ_rem : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ),
        (∀ i, τ_seq i ∈ K_blk) ∧ τ_rem ∈ K_rem ∧
        M = reindexMat (finCongr (by rw [← pow_mul, mul_comm n₀ m, ← pow_add, hN]))
          (kronMat (kronListMat m τ_seq) τ_rem) }

/-- A finite block covering of size `M ≥ 1` at block size `n₀` and total length `N = m n₀ + r₀`
(Definition 1 of `main.tex`: nonempty convex compact sets `K_blk j ⊆ 𝒮(H^{⊗ n₀})` and `K_rem j ⊆ 𝒮(H^{⊗ r₀})`). -/
structure BlockCover (d n₀ N M : ℕ) where
  K_blk : Fin M → Set (Matrix (Fin (d ^ n₀)) (Fin (d ^ n₀)) ℂ)
  K_rem : Fin M → Set (Matrix (Fin (d ^ (N % n₀))) (Fin (d ^ (N % n₀))) ℂ)
  hblk_ne : ∀ j, (K_blk j).Nonempty
  hblk_sub : ∀ j, K_blk j ⊆ DensitySet (d ^ n₀)
  hblk_conv : ∀ j, Convex ℝ (K_blk j)
  hblk_comp : ∀ j, IsCompact (K_blk j)
  hrem_ne : ∀ j, (K_rem j).Nonempty
  hrem_sub : ∀ j, K_rem j ⊆ DensitySet (d ^ (N % n₀))
  hrem_conv : ∀ j, Convex ℝ (K_rem j)
  hrem_comp : ∀ j, IsCompact (K_rem j)

/-- Helper arithmetic: `(N / n₀) * n₀ + N % n₀ = N`. -/
lemma div_mul_add_mod_eq (N n₀ : ℕ) : (N / n₀) * n₀ + N % n₀ = N := by
  rw [mul_comm]; exact Nat.div_add_mod N n₀

/-- Forward `D_max` covering slack `ℓ_fwd(A_N; C)`. -/
def lFwd {d n₀ N M : ℕ} (A_N : Set (Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ))
    (C : BlockCover d n₀ N M) : EReal :=
  ⨆ ρ ∈ A_N, ⨅ τ ∈ convexHull ℝ (⋃ j : Fin M,
      blockProdSet d n₀ (N / n₀) (N % n₀) (div_mul_add_mod_eq N n₀) (C.K_blk j) (C.K_rem j)),
    dMax τ ρ

/-- Backward `D_max` covering slack `ℓ_bwd(A_N; C)`. -/
def lBwd {d n₀ N M : ℕ} (A_N : Set (Matrix (Fin (d ^ N)) (Fin (d ^ N)) ℂ))
    (C : BlockCover d n₀ N M) : EReal :=
  ⨆ j : Fin M, ⨆ τ ∈ blockProdSet d n₀ (N / n₀) (N % n₀) (div_mul_add_mod_eq N n₀) (C.K_blk j) (C.K_rem j),
    ⨅ ρ' ∈ A_N, dMax ρ' τ

/-- Finite-block covering defect at block size `n₀` and total length `N`:
`inf_{M ≥ 1, C} (log M + lFwd + lBwd) / N`. -/
def finiteCovDefect {d : ℕ} (A : (N : ℕ) → Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ))
    (n₀ N : ℕ) : EReal :=
  ⨅ (M : ℕ) (_ : 0 < M) (C : BlockCover d (n₀ + 1) (N + 1) M),
    (((Real.log (M : ℝ) : EReal) + lFwd (A N) C + lBwd (A N) C) / ((N + 1 : ℕ) : EReal))

/-- Asymptotic block-covering defect `Δ_cov(A)` (Definition 1, Eq. (`eq:dcov-def`)). -/
def deltaCov {d : ℕ} (A : (N : ℕ) → Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ)) : EReal :=
  Filter.liminf (fun n₀ : ℕ => Filter.limsup (fun N : ℕ => finiteCovDefect A n₀ N) Filter.atTop) Filter.atTop

/-- Canonical 1-element self-covering for a sequence `A` of nonempty convex compact sets
(sets `K_blk 0 = A n₀`, `K_rem 0 = if r₀ = 0 then {1} else A (r₀ - 1)`). -/
def selfBlockCover {d : ℕ}
    (A : (N : ℕ) → Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ))
    (hA_ne : ∀ N, (A N).Nonempty) (hA_sub : ∀ N, A N ⊆ DensitySet (d ^ (N + 1)))
    (hA_conv : ∀ N, Convex ℝ (A N)) (hA_comp : ∀ N, IsCompact (A N))
    (n₀ N : ℕ) : BlockCover d (n₀ + 1) (N + 1) 1 where
  K_blk _ := A n₀
  K_rem _ :=
    if h0 : (N + 1) % (n₀ + 1) = 0 then
      {reindexMat (finCongr (by rw [h0, pow_zero])) (1 : Matrix (Fin 1) (Fin 1) ℂ)}
    else
      reindexMat (finCongr (by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)])) '' A ((N + 1) % (n₀ + 1) - 1)
  hblk_ne _ := hA_ne n₀
  hblk_sub _ := hA_sub n₀
  hblk_conv _ := hA_conv n₀
  hblk_comp _ := hA_comp n₀
  hrem_ne _ := by
    split_ifs with h0
    · exact ⟨_, Set.mem_singleton _⟩
    · exact (hA_ne _).image _
  hrem_sub _ := by
    split_ifs with h0
    · rintro _ rfl
      refine ⟨reindexMat_posSemidef _ Matrix.PosSemidef.one, ?_⟩
      rw [reindexMat_trace]; simp [Matrix.trace]
    · rintro _ ⟨ρ, hρ, rfl⟩
      exact ⟨reindexMat_posSemidef _ (hA_sub _ hρ).1, by rw [reindexMat_trace]; exact (hA_sub _ hρ).2⟩
  hrem_conv _ := by
    split_ifs with h0
    · exact convex_singleton _
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨ρ₁, hρ₁, rfl⟩; rcases hy with ⟨ρ₂, hρ₂, rfl⟩
      refine ⟨a • ρ₁ + b • ρ₂, hA_conv _ hρ₁ hρ₂ ha hb hab, ?_⟩
      ext i j; simp [reindexMat, Matrix.add_apply, Matrix.smul_apply]
  hrem_comp _ := by
    split_ifs with h0
    · exact isCompact_singleton
    · refine (hA_comp _).image ?_
      unfold reindexMat
      fun_prop

/-- Asymptotic block-sub-separability defect `Δ_sep(A)` (Definition 1, Eq. (`eq:dsep-def`)). -/
def deltaSep {d : ℕ}
    (A : (N : ℕ) → Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ))
    (hA_ne : ∀ N, (A N).Nonempty) (hA_sub : ∀ N, A N ⊆ DensitySet (d ^ (N + 1)))
    (hA_conv : ∀ N, Convex ℝ (A N)) (hA_comp : ∀ N, IsCompact (A N)) : EReal :=
  Filter.liminf (fun n₀ : ℕ => Filter.limsup (fun N : ℕ =>
    lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) / ((N + 1 : ℕ) : EReal)) Filter.atTop) Filter.atTop

/-- When `A` is tensor-stable (`A_m ⊗ A_n ⊆ A_{m+n}`), `selfBlockCover` has `lBwd ≤ 0`,
hence `Δ_cov(A) ≤ Δ_sep(A)` (Definition 1, Eq. (`eq:dsep-def`)). -/
lemma deltaCov_le_deltaSep {d : ℕ}
    (A : (N : ℕ) → Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ))
    (hA_ne : ∀ N, (A N).Nonempty) (hA_sub : ∀ N, A N ⊆ DensitySet (d ^ (N + 1)))
    (hA_conv : ∀ N, Convex ℝ (A N)) (hA_comp : ∀ N, IsCompact (A N))
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ A m, ∀ ρ₂ ∈ A n,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ A (m + n + 1)) :
    deltaCov A ≤ deltaSep A hA_ne hA_sub hA_conv hA_comp := by
  -- Helper: `blockProdSet` of `selfBlockCover` is contained in `A N`!
  have hprod_sub : ∀ (n₀ N : ℕ),
      blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
        (div_mul_add_mod_eq (N + 1) (n₀ + 1))
        ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_blk 0)
        ((selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N).K_rem 0) ⊆ A N := by
    intro n₀ N
    -- First prove `m`-fold tensor product of `A n₀` lies in `A (m * (n₀ + 1) - 1)` for `m ≥ 1`!
    have hm_ts : ∀ (m : ℕ) (hm : 0 < m)
        (τ_seq : Fin m → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
        (∀ i, τ_seq i ∈ A n₀) →
        reindexMat (finCongr (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel (Nat.mul_pos hm (Nat.succ_pos n₀))]))
          (kronListMat m τ_seq) ∈ A (m * (n₀ + 1) - 1) := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      induction k with
      | zero =>
          intro τ_seq hτ
          have heq_idx : 1 * (n₀ + 1) - 1 = n₀ := by omega
          have hcast : ∀ h_eq : (d ^ (n₀ + 1)) ^ 1 = d ^ (1 * (n₀ + 1) - 1 + 1),
              reindexMat (finCongr h_eq) (kronListMat 1 τ_seq) =
              reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) heq_idx.symm)) (τ_seq 0) := by
            intro h_eq; ext i j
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
              reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hn'.symm)) (τ_seq 0) ∈ A n' := by
            rintro _ rfl; simpa [reindexMat] using hτ 0
          exact htrans _ heq_idx
      | succ k ih =>
          intro τ_seq hτ
          have hk1 : 0 < k + 1 := Nat.succ_pos k
          have hprev := ih hk1 (fun i => τ_seq i.succ) (fun i => hτ i.succ)
          have hcomb := hA_ts n₀ ((k + 1) * (n₀ + 1) - 1) (τ_seq 0) (hτ 0) _ hprev
          have hidx : n₀ + ((k + 1) * (n₀ + 1) - 1) + 1 = (k + 2) * (n₀ + 1) - 1 := by
            have h1 : 1 ≤ (k + 1) * (n₀ + 1) := Nat.mul_pos hk1 (Nat.succ_pos n₀)
            have h2 : (k + 2) * (n₀ + 1) = (k + 1) * (n₀ + 1) + (n₀ + 1) := by ring
            omega
          have hmat_eq : ∀ (h_eq : (d ^ (n₀ + 1)) ^ (k + 2) = d ^ ((k + 2) * (n₀ + 1) - 1 + 1))
              (h_prev_eq : (d ^ (n₀ + 1)) ^ (k + 1) = d ^ ((k + 1) * (n₀ + 1) - 1 + 1)),
              reindexMat (finCongr h_eq) (kronListMat (k + 2) τ_seq) =
              reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx))
                (reindexMat (finPowAddSuccEquiv d n₀ ((k + 1) * (n₀ + 1) - 1))
                  (kronMat (τ_seq 0) (reindexMat (finCongr h_prev_eq) (kronListMat (k + 1) (fun i => τ_seq i.succ))))) := by
            intro h_eq h_prev_eq; ext i j
            simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
              kronMat, Matrix.of_apply, finPowSuccEquiv, finPowAddSuccEquiv, finCongr_symm,
              finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
            congr 1
            · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
            · congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
          rw [hmat_eq _ (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel (Nat.mul_pos hk1 (Nat.succ_pos n₀))])]
          have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
              M ∈ A m₁ → reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ A m₂ := by
            rintro _ _ rfl M hM; simpa [reindexMat] using hM
          exact htrans _ _ hidx _ hcomb
    rintro _ ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩
    let m := (N + 1) / (n₀ + 1)
    let r₀ := (N + 1) % (n₀ + 1)
    have hdiv : m * (n₀ + 1) + r₀ = N + 1 := div_mul_add_mod_eq (N + 1) (n₀ + 1)
    by_cases hr0 : r₀ = 0
    · -- `r₀ = 0` ⇒ `m > 0`, `m * (n₀ + 1) = N + 1`, `τ_rem = 1`!
      have hm_pos : 0 < m := by
        have : m * (n₀ + 1) = N + 1 := by omega
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at this
      have hrem_eq : τ_rem = reindexMat (finCongr (by rw [show (N + 1) % (n₀ + 1) = 0 from hr0, pow_zero])) (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
        simpa [selfBlockCover, r₀, hr0] using hτ_rem
      have hidx : m * (n₀ + 1) - 1 = N := by omega
      have h1 := hm_ts m hm_pos τ_seq hτ_seq
      have heq_mat : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
          (kronMat (kronListMat m τ_seq) τ_rem) =
          reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx))
            (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel (Nat.mul_pos hm_pos (Nat.succ_pos n₀))]))
              (kronListMat m τ_seq)) := by
        have hpow0 : d ^ r₀ = 1 := by rw [hr0, pow_zero]
        have h11 : ∀ x y : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) x y = 1 := fun x y => by
          rw [Subsingleton.elim x y, Matrix.one_apply_eq]
        rw [hrem_eq]; ext i j
        simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
          finProdFinEquiv_symm_apply, finCongr_symm, Fin.divNat, Fin.modNat]
        have hpow0' : d ^ ((N + 1) % (n₀ + 1)) = 1 := hpow0
        rw [h11, mul_one]
        congr 1
        · apply Fin.ext; simp [finCongr, Equiv.coe_fn_mk, hpow0']
        · apply Fin.ext; simp [finCongr, Equiv.coe_fn_mk, hpow0']
      rw [heq_mat]
      have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
          M ∈ A m₁ → reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ A m₂ := by
        rintro _ _ rfl M hM; simpa [reindexMat] using hM
      exact htrans _ _ hidx _ h1
    · -- `r₀ > 0`: `τ_rem` comes from `A (r₀ - 1)`!
      have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0
      change τ_rem ∈ (if h0 : r₀ = 0 then _ else _) at hτ_rem
      rw [dif_neg hr0] at hτ_rem
      rcases hτ_rem with ⟨ρ_rem, hρ_rem, rfl⟩
      by_cases hm0 : m = 0
      · -- `m = 0` ⇒ `r₀ = N + 1`!
        have hm0' : (N + 1) / (n₀ + 1) = 0 := hm0
        have hr0_eqN : r₀ = N + 1 := by
          have := hdiv; rw [hm0, zero_mul, zero_add] at this; exact this
        have hidx : r₀ - 1 = N := by omega
        have heq_mat : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
            (kronMat (kronListMat m τ_seq)
              (reindexMat (finCongr (by rw [Nat.sub_add_cancel hr0_pos])) ρ_rem)) =
            reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx)) ρ_rem := by
          ext i j
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
            Matrix.of_apply, finProdFinEquiv_symm_apply, finCongr_symm, Fin.divNat, Fin.modNat]
          have hkl1 : ∀ a b : Fin ((d ^ (n₀ + 1)) ^ m), kronListMat m τ_seq a b = 1 := by
            intro a b
            have h0 : ∀ (k : ℕ) (hk : k = 0) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ)
                (u v : Fin ((d ^ (n₀ + 1)) ^ k)), kronListMat k f u v = 1 := by
              rintro _ rfl f u v
              have hu : u = v := Fin.ext (by have := u.isLt; have := v.isLt; simp only [pow_zero] at *; omega)
              subst hu; simp [kronListMat]
            exact h0 m hm0 τ_seq a b
          rw [hkl1, one_mul]
          congr 1
          · apply Fin.ext; simp only [Fin.val_cast, finCongr, Equiv.coe_fn_mk]
            exact Nat.mod_eq_of_lt (by rw [hr0_eqN]; exact i.isLt)
          · apply Fin.ext; simp only [Fin.val_cast, finCongr, Equiv.coe_fn_mk]
            exact Nat.mod_eq_of_lt (by rw [hr0_eqN]; exact j.isLt)
        rw [heq_mat]
        have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
            M ∈ A m₁ → reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ A m₂ := by
          rintro _ _ rfl M hM; simpa [reindexMat] using hM
        exact htrans _ _ hidx _ hρ_rem
      · -- `m > 0` and `r₀ > 0`: combine via `hA_ts`!
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have h1 := hm_ts m hm_pos τ_seq hτ_seq
        have hcomb := hA_ts (m * (n₀ + 1) - 1) (r₀ - 1) _ h1 ρ_rem hρ_rem
        have hidx : (m * (n₀ + 1) - 1) + (r₀ - 1) + 1 = N := by
          have : 1 ≤ m * (n₀ + 1) := Nat.mul_pos hm_pos (Nat.succ_pos n₀)
          omega
        have heq_mat : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
            (kronMat (kronListMat m τ_seq)
              (reindexMat (finCongr (by rw [Nat.sub_add_cancel hr0_pos])) ρ_rem)) =
            reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx))
              (reindexMat (finPowAddSuccEquiv d (m * (n₀ + 1) - 1) (r₀ - 1))
                (kronMat
                  (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel (Nat.mul_pos hm_pos (Nat.succ_pos n₀))]))
                    (kronListMat m τ_seq))
                  ρ_rem)) := by
          ext i j
          simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
            finPowAddSuccEquiv, finCongr_symm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
          have hpow1 : d ^ (r₀ - 1 + 1) = d ^ r₀ := by rw [Nat.sub_add_cancel hr0_pos]
          congr 1
          · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow1]
          · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow1]
        rw [heq_mat]
        have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
            M ∈ A m₁ → reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ A m₂ := by
          rintro _ _ rfl M hM; simpa [reindexMat] using hM
        exact htrans _ _ hidx _ hcomb
  -- Therefore `lBwd (A N) (selfBlockCover ...) ≤ 0` for all `n₀, N`, so `finiteCovDefect A n₀ N ≤ lFwd / (N + 1)`!
  have hpoint : ∀ n₀ N : ℕ, finiteCovDefect A n₀ N ≤
      lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) / ((N + 1 : ℕ) : EReal) := by
    intro n₀ N
    refine le_trans (iInf₂_le 1 zero_lt_one) (le_trans (iInf_le _ (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N)) ?_)
    have hbwd0 : lBwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) ≤ 0 := by
      refine iSup_le fun j => iSup₂_le fun τ hτ => ?_
      have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      exact le_trans (iInf₂_le τ (hprod_sub n₀ N hτ)) dMax_self
    have hlog1 : ((Real.log ((1 : ℕ) : ℝ) : EReal)) = 0 := by simp
    rw [hlog1, zero_add]
    have hnum : lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) +
        lBwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) ≤
        lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) := by
      calc lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) +
            lBwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N)
          ≤ lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) + 0 := add_le_add le_rfl hbwd0
        _ = lFwd (A N) (selfBlockCover A hA_ne hA_sub hA_conv hA_comp n₀ N) := add_zero _
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) hnum
  refine Filter.liminf_le_liminf (Eventually.of_forall fun n₀ => ?_)
  exact Filter.limsup_le_limsup (Eventually.of_forall fun N => hpoint n₀ N)

/-! ### 2. Theorem 4, Part 1: Quantitative Stability Bound (`thm:covering` Part 1) -/

/-- Finite-block sandwiched Hoeffding anti-divergence `H_N^{sand}(r) = sup_{t ∈ (0, 1)} (t r - t d_{1/(1-t), N})`. -/
def finiteSandHoeffding {D n : ℕ} {c₀ : ℝ} (H : BlockHypothesis D n c₀) (r : ℝ) : ℝ :=
  hoeffdingAntiDiv (dAlphaN H) r

set_option maxHeartbeats 1200000 in
/-- **Theorem 4, Part 1 (`thm:covering`, Eq. (`eq:dcov-bound`)):**
For every sequence of admissible `BlockHypothesis (d^(N+1)) (N+1) c₀` with primal- and
polar-tensor-stable `B_n`, and every `r ∈ ℝ`,
`upperExp s r ≤ limsup_N H_N^{sand}(r) + Δ_cov(A)` (in `EReal`). -/
theorem theorem4_part1_covering_bound {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (r : ℝ) :
    (upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r : EReal) ≤
      ((Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop : ℝ) : EReal) +
        deltaCov (fun N => (H N).A) := by
  classical
  let s : ℕ → ℝ → ℝ := fun N => finiteExp (H N).A (H N).B (N + 1)
  have hc₀ : 0 ≤ c₀ := (H 0).hc₀
  -- Helper: `finiteSandHoeffding (H N) r` is bounded in `[0, max r 0]`, so its `limsup` is finite!
  have hHN_nonneg : ∀ N, 0 ≤ finiteSandHoeffding (H N) r := by
    intro N
    have hbdd : BddAbove ((fun t : ℝ => t * r - t * dAlphaN (H N) (1 / (1 - t))) '' Set.Ioo (0 : ℝ) 1) := by
      refine ⟨max r 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
      have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
      have hd_nn : 0 ≤ dAlphaN (H N) (1 / (1 - t)) := by
        obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
        have hQc : 1 ≤ (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
            (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
            (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
          exact hQ1
        exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith)))
          (Real.log_nonneg hQc)
      nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set t : ℝ := min (1 / 2) (ε / (|r| + c₀ + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hle1 : t * r - t * dAlphaN (H N) (1 / (1 - t)) ≤ finiteSandHoeffding (H N) r :=
      le_csSup hbdd ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith) (by linarith)
    have hd_le : dAlphaN (H N) (1 / (1 - t)) ≤ c₀ := by
      obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
      have hQc : (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal ≤
          Real.exp (((N + 1 : ℕ) : ℝ) * c₀ * (1 / (1 - t) - 1)) := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
          (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
        exact hQe
      have hlog := Real.log_le_log (by
        have : 1 ≤ (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
            (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
            (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
          exact hQ1
        linarith) hQc
      rw [Real.log_exp] at hlog
      unfold dAlphaN
      have hden : 0 < ((N + 1 : ℕ) : ℝ) * (1 / (1 - t) - 1) := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos N)) (by linarith)
      rw [one_div_mul_eq_div, div_le_iff₀ hden]; linarith
    have ht_bd : t * (|r| + c₀ + 1) ≤ ε :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < |r| + c₀ + 1)).mp (min_le_right _ _)
    have : -t * |r| ≤ t * r := by nlinarith [neg_abs_le r, ht0]
    nlinarith
  have hHN_ub : ∀ N, finiteSandHoeffding (H N) r ≤ max r 0 := fun N => by
    refine csSup_le ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
    have hd_nn : 0 ≤ dAlphaN (H N) (1 / (1 - t)) := by
      obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
      have hQc : 1 ≤ (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
          (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
        exact hQ1
      exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (Real.log_nonneg hQc)
    nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
  -- Case `r ≤ 0`: `s N r = 0` identically, and `limsup H_N ≥ 0`, `Δ_cov ≥ 0`!
  by_cases hr0 : r ≤ 0
  · have hs0 : upperExp s r = 0 := by
      have hfun : (fun N => s N r) = fun _ => (0 : ℝ) := funext fun N => (H N).lemma1_basic_sn.1 r hr0
      unfold upperExp; rw [hfun]; exact tendsto_const_nhds.limsup_eq
    rw [hs0, EReal.coe_zero]
    have hH_ge0 : (0 : ℝ) ≤ Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop := by
      by_contra hlt; push Not at hlt
      have hev := Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_of ⟨max r 0, hHN_ub⟩)
      obtain ⟨N, hN⟩ := hev.exists
      linarith [hHN_nonneg N]
    have hcov_ge0 : (0 : EReal) ≤ deltaCov (fun N => (H N).A) := by
      refine le_trans (le_of_eq (tendsto_const_nhds (x := (0 : EReal)) (f := (Filter.atTop : Filter ℕ))).liminf_eq.symm) ?_
      refine Filter.liminf_le_liminf (Eventually.of_forall fun n₀ => ?_)
      refine le_trans (le_of_eq (tendsto_const_nhds (x := (0 : EReal)) (f := (Filter.atTop : Filter ℕ))).limsup_eq.symm) ?_
      refine Filter.limsup_le_limsup (Eventually.of_forall fun N => ?_)
      refine le_iInf₂ fun M hM => le_iInf fun C => ?_
      refine EReal.div_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
      · exact EReal.coe_nonneg.mpr (Real.log_nonneg (Nat.one_le_cast.mpr hM))
      · obtain ⟨ρ₀, hρ₀⟩ := (H N).hA_ne
        refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ (H N).A) => _) ρ₀ hρ₀)
        refine le_iInf₂ fun τ hτ => dMax_nonneg ?_ ((H N).hA_sub hρ₀)
        -- Every `τ ∈ convexHull (⋃ j, blockProdSet ...)` is in `DensitySet`!
        have hconv_D : Convex ℝ (DensitySet (d ^ (N + 1))) := by
          intro A hA B hB a b ha hb hab
          refine ⟨(posSemidef_smul_real hA.1 ha).add (posSemidef_smul_real hB.1 hb), ?_⟩
          have hsmul : ∀ (c : ℝ) (M : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ),
              c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
          rw [Matrix.trace_add, hsmul a A, hsmul b B, Matrix.trace_smul, Matrix.trace_smul,
            hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
        refine convexHull_min ?_ hconv_D hτ
        rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
        refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1) (C.hrem_sub j hτ_rem).1), ?_⟩
        rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hτ_rem).2, mul_one]
        -- Trace of `kronListMat m τ_seq` is `∏ i, (τ_seq i).trace = 1`!
        have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
            (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
          intro k; induction k with
          | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
          | succ k ih =>
              intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]
              exact ih (fun i => f i.succ) (fun i => hf i.succ)
        exact htr_list _ τ_seq fun i => (C.hblk_sub j (hτ_seq i)).2
      · let j₀ : Fin M := ⟨0, hM⟩
        obtain ⟨τ₀, hτ₀⟩ := C.hblk_ne j₀
        obtain ⟨τr, hτr⟩ := C.hrem_ne j₀
        set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
          (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => τ₀)) τr)
        have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
            (div_mul_add_mod_eq (N + 1) (n₀ + 1)) (C.K_blk j₀) (C.K_rem j₀) :=
          ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
        refine le_trans ?_ (le_iSup (f := fun j => _) j₀)
        refine le_trans ?_ (le_iSup₂ (f := fun τ (_ : τ ∈ _) => _) τ_p hτ_p_mem)
        refine le_iInf₂ fun ρ' hρ' => dMax_nonneg ((H N).hA_sub hρ') ?_
        refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j₀ hτ₀).1) (C.hrem_sub j₀ hτr).1), ?_⟩
        rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j₀ hτr).2, mul_one]
        have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
            (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
          intro k; induction k with
          | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
          | succ k ih =>
              intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]
              exact ih (fun i => f i.succ) (fun i => hf i.succ)
        exact htr_list _ _ fun _ => (C.hblk_sub j₀ hτ₀).2
    exact add_nonneg (EReal.coe_nonneg.mpr hH_ge0) hcov_ge0
  -- Main case: `r > 0`!
  push Not at hr0
  -- If `deltaCov = ⊤`, the RHS is `⊤`, trivial!
  by_cases hcov_top : deltaCov (fun N => (H N).A) = ⊤
  · rw [hcov_top, EReal.coe_add_top]; exact le_top
  -- Otherwise, prove for every `n₀ : ℕ` and every `ε_tol > 0`:
  -- `upperExp s r ≤ limsup_N H_N^{sand}(r) + limsup_N finiteCovDefect A n₀ N + ε_tol + log(4 v_{n₀+1}) / (n₀ + 1)`!
  -- Wait: first show for each fixed `n₀ : ℕ`, `ε_tol > 0`, and `N` sufficiently large (so `m = (N+1)/(n₀+1) ≥ m₀`):
  -- for every `M > 0` and `C : BlockCover d (n₀+1) (N+1) M` with finite `lFwd, lBwd`:
  -- `s N r ≤ finiteSandHoeffding (H N) r + ε_tol + log(4 v_{n₀+1}) / (n₀ + 1) + (log M + lFwd + lBwd + (n₀+1)*(r + c₀)) / (N + 1)`!
  have hmain_n0 : ∀ (n₀ : ℕ) (ε_tol : ℝ), 0 < ε_tol →
      (upperExp s r : EReal) ≤
        ((Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop : ℝ) : EReal) +
        Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop +
        ((ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    intro n₀ ε_tol hε_tol
    obtain ⟨m₀, hm₀_pos, huniv⟩ := lemma2_part2_univ_test (n₀ := n₀) H hB_polar hε_tol
    -- Core finite-`N` inequality for all `N` with `(N + 1) / (n₀ + 1) ≥ m₀`!
    have hfin_N : ∀ N : ℕ, m₀ * (n₀ + 1) ≤ N + 1 →
        (s N r : EReal) ≤
          (finiteSandHoeffding (H N) r : EReal) +
          finiteCovDefect (fun k => (H k).A) n₀ N +
          ((ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
            (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      intro N hN_ge
      let m : ℕ := (N + 1) / (n₀ + 1)
      let r₀ : ℕ := (N + 1) % (n₀ + 1)
      have hm_ge : m₀ ≤ m := (Nat.le_div_iff_mul_le (Nat.succ_pos n₀)).mpr hN_ge
      have hm_pos : 0 < m := lt_of_lt_of_le hm₀_pos hm_ge
      have hmn_pos : 0 < m * (n₀ + 1) := Nat.mul_pos hm_pos (Nat.succ_pos n₀)
      have hdiv : m * (n₀ + 1) + r₀ = N + 1 := div_mul_add_mod_eq (N + 1) (n₀ + 1)
      have hr₀_lt : r₀ < n₀ + 1 := Nat.mod_lt (N + 1) (Nat.succ_pos n₀)
      -- Unpack `finiteCovDefect`: show for every `M > 0` and `C : BlockCover d (n₀+1) (N+1) M`:
      -- `(s N r : EReal) ≤ finiteSandHoeffding + (log M + lFwd + lBwd)/(N+1) + error`!
      rw [add_right_comm, ← EReal.coe_add, add_comm]
      refine le_trans ?_ (le_of_eq rfl)
      -- Use `le_iInf` on `finiteCovDefect`:
      have hstep : ∀ (M : ℕ) (hM : 0 < M) (C : BlockCover d (n₀ + 1) (N + 1) M),
          (s N r : EReal) ≤
            (((Real.log (M : ℝ) : EReal) + lFwd (H N).A C + lBwd (H N).A C) / ((N + 1 : ℕ) : EReal)) +
            ((finiteSandHoeffding (H N) r +
              (ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
                (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ)) : ℝ) : EReal) := by
        intro M hM C
        -- If `lFwd = ⊤` or `lBwd = ⊤`, RHS is `⊤`!
        by_cases hfwd_top : lFwd (H N).A C = ⊤
        · rw [hfwd_top, EReal.coe_add_top]
          by_cases hbwd_bot : lBwd (H N).A C = ⊥
          · -- Impossible since `lBwd ≥ 0`!
            exfalso
            let j₀ : Fin M := ⟨0, hM⟩
            obtain ⟨τ₀, hτ₀⟩ := C.hblk_ne j₀
            obtain ⟨τr, hτr⟩ := C.hrem_ne j₀
            set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
              (kronMat (kronListMat m (fun _ => τ₀)) τr)
            have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j₀) (C.K_rem j₀) :=
              ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
            have hge0 : (0 : EReal) ≤ lBwd (H N).A C := by
              refine le_trans ?_ (le_iSup (f := fun j => _) j₀)
              refine le_trans ?_ (le_iSup₂ (f := fun τ (_ : τ ∈ _) => _) τ_p hτ_p_mem)
              refine le_iInf₂ fun ρ' hρ' => dMax_nonneg ((H N).hA_sub hρ') ?_
              refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j₀ hτ₀).1) (C.hrem_sub j₀ hτr).1), ?_⟩
              rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j₀ hτr).2, mul_one]
              have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
                  (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
                intro k; induction k with
                | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
                | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
              exact htr_list _ _ fun _ => (C.hblk_sub j₀ hτ₀).2
            rw [hbwd_bot] at hge0; exact not_lt.mpr hge0 (EReal.bot_lt_coe 0)
          · rw [EReal.top_add_of_ne_bot hbwd_bot, ← EReal.coe_natCast, EReal.div_eq_inv_mul,
              EReal.mul_top_of_pos (by
                have hpos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
                have hinv : ((((N + 1 : ℕ) : ℝ) : EReal))⁻¹ = ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := by
                  rw [← EReal.coe_inv]
                rw [hinv]; exact EReal.coe_pos.mpr hpos),
              EReal.top_add_coe]; exact le_top
        by_cases hbwd_top : lBwd (H N).A C = ⊤
        · rw [hbwd_top]
          have hfwd_ne_bot : ((Real.log (M : ℝ) : EReal) + lFwd (H N).A C) ≠ ⊥ := by
            intro hbot
            have hfwd_ge0 : (0 : EReal) ≤ lFwd (H N).A C := by
              obtain ⟨ρ₀, hρ₀⟩ := (H N).hA_ne
              refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ (H N).A) => _) ρ₀ hρ₀)
              refine le_iInf₂ fun τ hτ => dMax_nonneg ?_ ((H N).hA_sub hρ₀)
              have hconv_D : Convex ℝ (DensitySet (d ^ (N + 1))) := by
                intro A hA B hB a b ha hb hab
                refine ⟨(posSemidef_smul_real hA.1 ha).add (posSemidef_smul_real hB.1 hb), ?_⟩
                have hsmul : ∀ (c : ℝ) (M : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ),
                    c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
                rw [Matrix.trace_add, hsmul a A, hsmul b B, Matrix.trace_smul, Matrix.trace_smul,
                  hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
              refine convexHull_min ?_ hconv_D hτ
              rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
              refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1) (C.hrem_sub j hτ_rem).1), ?_⟩
              rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hτ_rem).2, mul_one]
              have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
                  (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
                intro k; induction k with
                | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
                | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
              exact htr_list _ τ_seq fun i => (C.hblk_sub j (hτ_seq i)).2
            have hge0 : (0 : EReal) ≤ (Real.log (M : ℝ) : EReal) + lFwd (H N).A C :=
              add_nonneg (EReal.coe_nonneg.mpr (Real.log_nonneg (Nat.one_le_cast.mpr hM))) hfwd_ge0
            rw [hbot] at hge0; exact not_lt.mpr hge0 (EReal.bot_lt_coe 0)
          rw [EReal.add_top_of_ne_bot hfwd_ne_bot, ← EReal.coe_natCast, EReal.div_eq_inv_mul,
            EReal.mul_top_of_pos (by
              have hpos : (0 : ℝ) < (((N + 1 : ℕ) : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
              have hinv : ((((N + 1 : ℕ) : ℝ) : EReal))⁻¹ = ((((N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := by
                rw [← EReal.coe_inv]
              rw [hinv]; exact EReal.coe_pos.mpr hpos),
            EReal.top_add_coe]; exact le_top
        -- Now both `lFwd` and `lBwd` are finite reals!
        have hfwd_ge0 : (0 : EReal) ≤ lFwd (H N).A C := by
          obtain ⟨ρ₀, hρ₀⟩ := (H N).hA_ne
          refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ (H N).A) => _) ρ₀ hρ₀)
          refine le_iInf₂ fun τ hτ => dMax_nonneg ?_ ((H N).hA_sub hρ₀)
          have hconv_D : Convex ℝ (DensitySet (d ^ (N + 1))) := by
            intro A hA B hB a b ha hb hab
            refine ⟨(posSemidef_smul_real hA.1 ha).add (posSemidef_smul_real hB.1 hb), ?_⟩
            have hsmul : ∀ (c : ℝ) (M : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ),
                c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
            rw [Matrix.trace_add, hsmul a A, hsmul b B, Matrix.trace_smul, Matrix.trace_smul,
              hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
          refine convexHull_min ?_ hconv_D hτ
          rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
          refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1) (C.hrem_sub j hτ_rem).1), ?_⟩
          rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hτ_rem).2, mul_one]
          have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
              (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
            intro k; induction k with
            | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
            | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
          exact htr_list _ τ_seq fun i => (C.hblk_sub j (hτ_seq i)).2
        have hbwd_ge0 : (0 : EReal) ≤ lBwd (H N).A C := by
          let j₀ : Fin M := ⟨0, hM⟩
          obtain ⟨τ₀, hτ₀⟩ := C.hblk_ne j₀
          obtain ⟨τr, hτr⟩ := C.hrem_ne j₀
          set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
            (kronMat (kronListMat m (fun _ => τ₀)) τr)
          have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j₀) (C.K_rem j₀) :=
            ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
          refine le_trans ?_ (le_iSup (f := fun j => _) j₀)
          refine le_trans ?_ (le_iSup₂ (f := fun τ (_ : τ ∈ _) => _) τ_p hτ_p_mem)
          refine le_iInf₂ fun ρ' hρ' => dMax_nonneg ((H N).hA_sub hρ') ?_
          refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j₀ hτ₀).1) (C.hrem_sub j₀ hτr).1), ?_⟩
          rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j₀ hτr).2, mul_one]
          have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
              (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
            intro k; induction k with
            | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
            | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
          exact htr_list _ _ fun _ => (C.hblk_sub j₀ hτ₀).2
        set lf : ℝ := (lFwd (H N).A C).toReal
        set lb : ℝ := (lBwd (H N).A C).toReal
        have hlf_coe : (lf : EReal) = lFwd (H N).A C :=
          EReal.coe_toReal hfwd_top (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hfwd_ge0))
        have hlb_coe : (lb : EReal) = lBwd (H N).A C :=
          EReal.coe_toReal hbwd_top (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hbwd_ge0))
        rw [← hlf_coe, ← hlb_coe, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_natCast,
          ← EReal.coe_div, ← EReal.coe_add, EReal.coe_le_coe_iff]
        -- Step 1: For each `j : Fin M`, get universal test `T_blk j` on `Fin (d ^ (m * (n₀ + 1) - 1 + 1))`!
        choose T_blk hT_blk_eff hT_blk_mu hT_blk_acc using
          fun j : Fin M => huniv (C.K_blk j) (C.hblk_ne j) (C.hblk_sub j) r hr0 m hm_ge
        -- Step 2: Tensor with `exp(-r₀ * r) • I_{r₀}` and average `T_N := M⁻¹ ∑ j, T_N j`!
        let T_N_j : Fin M → Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ := fun j =>
          reindexMat (finCongr (by rw [← pow_add, Nat.sub_add_cancel hmn_pos, hdiv]))
            (kronMat (T_blk j) (((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ)))
        let T_N : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ :=
          ((((M : ℝ)⁻¹ : ℝ) : ℂ)) • ∑ j : Fin M, T_N_j j
        have hT_N_j_eff : ∀ j : Fin M, T_N_j j ∈ EffectSet (d ^ (N + 1)) := fun j => by
          have hrem_eff : ((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) ∈ EffectSet (d ^ r₀) := by
            refine ⟨posSemidef_smul_real Matrix.PosSemidef.one (Real.exp_pos _).le, ?_⟩
            rw [Matrix.le_iff]
            have hsub : (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) - ((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ) • 1 =
                ((1 - Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ) • 1 := by ext i k; simp; ring
            rw [hsub]; exact posSemidef_smul_real Matrix.PosSemidef.one
              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) r₀, hr0])))
          exact reindexMat_effectSet _ (kronMat_effectSet (hT_blk_eff j) hrem_eff)
        have hT_N_eff : T_N ∈ EffectSet (d ^ (N + 1)) := by
          refine ⟨posSemidef_smul_real (posSemidef_finset_sum _ _ fun j _ => (hT_N_j_eff j).1) (by positivity), ?_⟩
          have hsum_le : ∑ j : Fin M, T_N_j j ≤ ((M : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ) := by
            have h1 : ((M : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ) =
                ∑ _j : Fin M, (1 : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
              ext i k; by_cases h : i = k <;> simp [h]
            rw [h1, Matrix.le_iff, ← Finset.sum_sub_distrib]
            exact posSemidef_finset_sum _ _ fun j _ => Matrix.le_iff.mp (hT_N_j_eff j).2
          rw [Matrix.le_iff]
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          have hsc := posSemidef_smul_real (Matrix.le_iff.mp hsum_le) (inv_nonneg.mpr hM_pos.le)
          rwa [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hM_pos.ne',
            Complex.ofReal_one, one_smul] at hsc
        -- Support function bound: `supportFunc (H N).B T_N ≤ exp(-(N + 1) * r)`!
        have hT_N_mu : supportFunc (H N).B T_N ≤ Real.exp (-((N + 1 : ℕ) : ℝ) * r) := by
          have hTj_mu : ∀ j : Fin M, supportFunc (H N).B (T_N_j j) ≤ Real.exp (-((N + 1 : ℕ) : ℝ) * r) := fun j => by
            -- `exp((m*(n₀+1)) * r) • T_blk j ∈ posPolar (H (m*(n₀+1) - 1)).B`!
            set ω₁ := ((Real.exp (((m * (n₀ + 1) : ℕ) : ℝ) * r) : ℝ) : ℂ) • T_blk j
            have hω₁_pol : ω₁ ∈ posPolar (H (m * (n₀ + 1) - 1)).B := by
              refine ⟨posSemidef_smul_real (hT_blk_eff j).1 (Real.exp_pos _).le, ?_⟩
              rw [supportFunc_smul (H (m * (n₀ + 1) - 1)).hB_ne (H (m * (n₀ + 1) - 1)).hB_comp (Real.exp_pos _).le]
              calc Real.exp (((m * (n₀ + 1) : ℕ) : ℝ) * r) * supportFunc (H (m * (n₀ + 1) - 1)).B (T_blk j)
                  ≤ Real.exp (((m * (n₀ + 1) : ℕ) : ℝ) * r) * Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * r) :=
                    mul_le_mul_of_nonneg_left (hT_blk_mu j) (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, show ((m * (n₀ + 1) : ℕ) : ℝ) * r + -((m * (n₀ + 1) : ℕ) : ℝ) * r = 0 by ring, Real.exp_zero]
            by_cases hr0_eq : r₀ = 0
            · have hidx : m * (n₀ + 1) - 1 = N := by omega
              have hT_eq : T_N_j j = reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx)) (T_blk j) := by
                ext i k
                simp only [T_N_j, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
                  Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, finProdFinEquiv_symm_apply,
                  finCongr_symm, Fin.divNat, Fin.modNat, smul_eq_mul]
                have hpow0 : d ^ r₀ = 1 := by rw [hr0_eq, pow_zero]
                have hexp0 : Real.exp (-(r₀ : ℝ) * r) = 1 := by rw [hr0_eq]; simp
                have hmod : ∀ x : Fin (d ^ (m * (n₀ + 1) - 1 + 1) * d ^ r₀),
                    (⟨x.val % d ^ r₀, Nat.mod_lt _ (by rw [hpow0]; exact zero_lt_one)⟩ : Fin (d ^ r₀)) =
                    ⟨0, by rw [hpow0]; exact zero_lt_one⟩ := fun x => by
                  apply Fin.ext; simp [hpow0, Nat.mod_one]
                simp only [hmod, hexp0, ↓reduceIte, Complex.ofReal_one, mul_one]
                congr 1 <;> apply Fin.ext <;> simp [hpow0, Nat.div_one, finCongr] <;> rfl
              rw [hT_eq]
              have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
                  supportFunc (H m₁).B M ≤ Real.exp (-((m₁ + 1 : ℕ) : ℝ) * r) →
                  supportFunc (H m₂).B (reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M) ≤
                    Real.exp (-((m₂ + 1 : ℕ) : ℝ) * r) := by
                rintro _ _ rfl M hM'; simpa [reindexMat] using hM'
              have hmu' : supportFunc (H (m * (n₀ + 1) - 1)).B (T_blk j) ≤
                  Real.exp (-((m * (n₀ + 1) - 1 + 1 : ℕ) : ℝ) * r) := by
                conv_rhs => rw [Nat.sub_add_cancel hmn_pos]
                exact hT_blk_mu j
              exact htrans _ _ hidx _ hmu'
            · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0_eq
              have hω₂_pol : (1 : Matrix (Fin (d ^ (r₀ - 1 + 1))) (Fin (d ^ (r₀ - 1 + 1))) ℂ) ∈ posPolar (H (r₀ - 1)).B :=
                one_mem_posPolar (H (r₀ - 1))
              have hcomb := hB_polar (m * (n₀ + 1) - 1) (r₀ - 1) ω₁ hω₁_pol 1 hω₂_pol
              have hidx : (m * (n₀ + 1) - 1) + (r₀ - 1) + 1 = N := by omega
              have hω_eq : ((Real.exp (((N + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) • T_N_j j =
                  reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hidx))
                    (reindexMat (finPowAddSuccEquiv d (m * (n₀ + 1) - 1) (r₀ - 1)) (kronMat ω₁ 1)) := by
                ext i k
                simp only [T_N_j, ω₁, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
                  kronMat, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, finPowAddSuccEquiv,
                  finCongr_symm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, smul_eq_mul]
                have hpow : d ^ (r₀ - 1 + 1) = d ^ r₀ := by rw [Nat.sub_add_cancel hr0_pos]
                have h1c : ((Real.exp (((N + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) * ((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ) =
                    ((Real.exp (((m * (n₀ + 1) : ℕ) : ℝ) * r) : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2
                  have hdiv' : ((m * (n₀ + 1) : ℕ) : ℝ) + (r₀ : ℝ) = ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
                  nlinarith
                simp only [Fin.ext_iff, Fin.val_cast, finCongr, Equiv.coe_fn_mk, hpow]
                by_cases hmod : i.val % d ^ r₀ = k.val % d ^ r₀
                · simp only [hmod, ↓reduceIte, mul_one]
                  calc ((Real.exp (((N + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) *
                        ((T_blk j) ⟨i.val / d ^ r₀, _⟩ ⟨k.val / d ^ r₀, _⟩ * ((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ))
                      = (((Real.exp (((N + 1 : ℕ) : ℝ) * r) : ℝ) : ℂ) * ((Real.exp (-(r₀ : ℝ) * r) : ℝ) : ℂ)) *
                          (T_blk j) ⟨i.val / d ^ r₀, _⟩ ⟨k.val / d ^ r₀, _⟩ := by ring
                    _ = ((Real.exp (((m * (n₀ + 1) : ℕ) : ℝ) * r) : ℝ) : ℂ) *
                          (T_blk j) ⟨i.val / d ^ r₀, _⟩ ⟨k.val / d ^ r₀, _⟩ := by rw [h1c]
                · simp only [hmod, ↓reduceIte, mul_zero]
              have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
                  M ∈ posPolar (H m₁).B →
                  reindexMat (finCongr (congrArg (fun t => d ^ (t + 1)) hm₁₂)) M ∈ posPolar (H m₂).B := by
                rintro _ _ rfl M hM'; simpa [reindexMat] using hM'
              have hpol_N := htrans _ _ hidx _ hcomb
              rw [← hω_eq] at hpol_N
              have h1 := hpol_N.2
              rw [supportFunc_smul (H N).hB_ne (H N).hB_comp (Real.exp_pos _).le] at h1
              have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-((N + 1 : ℕ) : ℝ) * r)).le
              rw [← mul_assoc, ← Real.exp_add, show -((N + 1 : ℕ) : ℝ) * r + ((N + 1 : ℕ) : ℝ) * r = 0 by ring,
                Real.exp_zero, one_mul, mul_one] at hmul
              exact hmul
          unfold supportFunc
          refine csSup_le ((H N).hB_ne.image _) ?_; rintro _ ⟨σ, hσ, rfl⟩
          simp only [T_N, trReal_smul_left]
          have hsum : trReal (∑ j : Fin M, T_N_j j) σ = ∑ j : Fin M, trReal (T_N_j j) σ := by
            simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
          rw [hsum]
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
          calc (M : ℝ)⁻¹ * ∑ j : Fin M, trReal (T_N_j j) σ
              ≤ (M : ℝ)⁻¹ * ∑ _j : Fin M, Real.exp (-((N + 1 : ℕ) : ℝ) * r) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hM_pos.le)
                have hbdd : BddAbove (trReal (T_N_j j) '' (H N).B) :=
                  ((H N).hB_comp.image (continuous_trReal_right _)).bddAbove
                exact le_trans (le_csSup hbdd ⟨σ, hσ, rfl⟩) (hTj_mu j)
            _ = Real.exp (-((N + 1 : ℕ) : ℝ) * r) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
        -- Step 3: Uniform bound on `blockHoeffding (n₀ + 1) (C.K_blk j) (H n₀).B r` via `lb`!
        have hH_blk_le : ∀ j : Fin M,
            blockHoeffding (n₀ + 1) (C.K_blk j) (H n₀).B r ≤
              finiteSandHoeffding (H N) r + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
                (lb + (r₀ : ℝ) * c₀) / ((m * (n₀ + 1) : ℕ) : ℝ) := by
          intro j
          -- For every `t ∈ (0, 1)`, put `α = 1 / (1 - t) > 1` and show
          -- `t * dAlphaN (H N) α - log(4 v_{n₀+1})/(n₀+1) - (lb + r₀ c₀)/(m(n₀+1)) ≤ blockPhi (n₀+1) (C.K_blk j) (H n₀).B t`!
          refine csSup_le ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          set α : ℝ := 1 / (1 - t)
          have hα : 1 < α := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
          have ht_eq : (α - 1) / α = t := by
            simp only [α]; field_simp [(by linarith [ht.2] : 1 - t ≠ 0)]; ring
          have hbdd_HN : BddAbove ((fun u : ℝ => u * r - u * dAlphaN (H N) (1 / (1 - u))) '' Set.Ioo (0 : ℝ) 1) := by
            refine ⟨max r 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩
            have hαu : 1 < 1 / (1 - u) := one_lt_one_div (by linarith [hu.2]) (by linarith [hu.1])
            obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hαu
            have hQc : 1 ≤ (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - u)) ρ' σ').toReal := by
              rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
                (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
                (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
              exact hQ1
            have hd_nn : 0 ≤ dAlphaN (H N) (1 / (1 - u)) :=
              mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (Real.log_nonneg hQc)
            nlinarith [hu.1, hu.2, le_max_left r 0, le_max_right r 0]
          have hHN_ge : t * r - t * dAlphaN (H N) α ≤ finiteSandHoeffding (H N) r :=
            le_csSup hbdd_HN ⟨t, ht, rfl⟩
          -- Relate `dAlphaN (H N) α` to `inf_{τ₀ ∈ K_blk j, σ ∈ (H n₀).B} sandwichedRenyiExp α τ₀ σ`!
          -- Fix any `τ₀ ∈ C.K_blk j`, `τr ∈ C.K_rem j`, `σ ∈ (H n₀).B`, and `δ > 0`:
          -- There exists `ρ' ∈ (H N).A` with `ρ' ≤ exp(lb + δ) • (τ₀^{⊗ m} ⊗ τr)`.
          have hd_sand_le : ∀ τ₀ ∈ C.K_blk j, ∀ σ ∈ (H n₀).B,
              (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp α ρ' σ') ≤
                ((Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) * (sandwichedRenyiExp α τ₀ σ) ^ m := by
            intro τ₀ hτ₀ σ hσ
            obtain ⟨τr, hτr⟩ := C.hrem_ne j
            set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
              (kronMat (kronListMat m (fun _ => τ₀)) τr)
            have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j) (C.K_rem j) :=
              ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
            -- Form `σ_N := σ^{⊗ m} ⊗ σ_ref(r₀) ∈ (H N).B`!
            have hσm_mem_gen : ∀ (k : ℕ) (hk : 0 < k),
                reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel (Nat.mul_pos hk (Nat.succ_pos n₀))]))
                  (kronListMat k (fun _ => σ)) ∈ (H (k * (n₀ + 1) - 1)).B := by
              intro k hk
              obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
              induction q with
              | zero =>
                  have heq_idx : 1 * (n₀ + 1) - 1 = n₀ := by omega
                  have hcast : ∀ h_eq : (d ^ (n₀ + 1)) ^ 1 = d ^ (1 * (n₀ + 1) - 1 + 1),
                      reindexMat (finCongr h_eq) (kronListMat 1 (fun _ => σ)) =
                      reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) heq_idx.symm)) σ := by
                    intro h_eq; ext i k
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
                      reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hn'.symm)) σ ∈ (H n').B := by
                    rintro _ rfl; simpa [reindexMat] using hσ
                  exact htrans _ heq_idx
              | succ q ih =>
                  have hq1 : 0 < q + 1 := Nat.succ_pos q
                  have hprev := ih hq1
                  have hcomb := hB_primal n₀ ((q + 1) * (n₀ + 1) - 1) σ hσ _ hprev
                  have hidx : n₀ + ((q + 1) * (n₀ + 1) - 1) + 1 = (q + 2) * (n₀ + 1) - 1 := by
                    have h1 : 1 ≤ (q + 1) * (n₀ + 1) := Nat.mul_pos hq1 (Nat.succ_pos n₀)
                    have h2 : (q + 2) * (n₀ + 1) = (q + 1) * (n₀ + 1) + (n₀ + 1) := by ring
                    omega
                  have hmat_eq : ∀ (h_eq : (d ^ (n₀ + 1)) ^ (q + 2) = d ^ ((q + 2) * (n₀ + 1) - 1 + 1))
                      (h_prev_eq : (d ^ (n₀ + 1)) ^ (q + 1) = d ^ ((q + 1) * (n₀ + 1) - 1 + 1)),
                      reindexMat (finCongr h_eq) (kronListMat (q + 2) (fun _ => σ)) =
                      reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hidx))
                        (reindexMat (finPowAddSuccEquiv d n₀ ((q + 1) * (n₀ + 1) - 1))
                          (kronMat σ (reindexMat (finCongr h_prev_eq) (kronListMat (q + 1) (fun _ => σ))))) := by
                    intro h_eq h_prev_eq; ext i l
                    simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
                      kronMat, Matrix.of_apply, finPowSuccEquiv, finPowAddSuccEquiv, finCongr_symm,
                      finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
                    congr 1
                    · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
                    · congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, h_prev_eq]
                  rw [hmat_eq _ (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel (Nat.mul_pos hq1 (Nat.succ_pos n₀))])]
                  have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
                      M ∈ (H m₁).B → reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hm₁₂)) M ∈ (H m₂).B := by
                    rintro _ _ rfl M hM'; simpa [reindexMat] using hM'
                  exact htrans _ _ hidx _ hcomb
            have hσm_mem := hσm_mem_gen m hm_pos
            -- Also compute `sandwichedRenyiExp α (kronListMat m (fun _ => τ₀)) (kronListMat m (fun _ => σ)) = (sandwichedRenyiExp α τ₀ σ) ^ m`!
            have hkl_dens : ∀ k : ℕ, kronListMat k (fun _ => τ₀) ∈ DensitySet ((d ^ (n₀ + 1)) ^ k) := fun k => by
              refine ⟨kronListMat_posSemidef k _ fun _ => (C.hblk_sub j hτ₀).1, ?_⟩
              induction k with
              | zero => simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
              | succ k ih => simp only [kronListMat, reindexMat_trace, kronMat_trace, (C.hblk_sub j hτ₀).2, one_mul]; exact ih
            have hkl_sub : ∀ k : ℕ, kronListMat k (fun _ => σ) ∈ SubNormSet ((d ^ (n₀ + 1)) ^ k) := fun k => by
              refine ⟨kronListMat_posSemidef k _ fun _ => ((H n₀).hB_sub hσ).1, ?_⟩
              induction k with
              | zero => simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one, Complex.one_re, le_rfl]
              | succ k ih =>
                  simp only [kronListMat, reindexMat_trace, kronMat_trace]
                  have h1 : σ.trace.im = 0 := by
                    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
                    exact Finset.sum_eq_zero fun i _ =>
                      Complex.conj_eq_iff_im.mp (congrFun (congrFun ((H n₀).hB_sub hσ).1.isHermitian.eq i) i)
                  have h2 : (kronListMat k (fun _ => σ)).trace.im = 0 := by
                    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
                    exact Finset.sum_eq_zero fun i _ =>
                      Complex.conj_eq_iff_im.mp (congrFun (congrFun (kronListMat_posSemidef k _ fun _ => ((H n₀).hB_sub hσ).1).isHermitian.eq i) i)
                  rw [Complex.mul_re, h1, h2, mul_zero, sub_zero]
                  have hnn1 : 0 ≤ σ.trace.re := by
                    have h := trReal_nonneg Matrix.PosSemidef.one ((H n₀).hB_sub hσ).1; rwa [trReal_one_left] at h
                  have hnn2 : 0 ≤ (kronListMat k (fun _ => σ)).trace.re := by
                    have h := trReal_nonneg Matrix.PosSemidef.one (kronListMat_posSemidef k _ fun _ => ((H n₀).hB_sub hσ).1)
                    rwa [trReal_one_left] at h
                  nlinarith [((H n₀).hB_sub hσ).2]
            have hsand_pow : ∀ (k : ℕ), sandwichedRenyiExp α (kronListMat k (fun _ => τ₀)) (kronListMat k (fun _ => σ)) =
                (sandwichedRenyiExp α τ₀ σ) ^ k := by
              intro k; induction k with
              | zero =>
                  simp only [kronListMat, pow_zero]
                  unfold sandwichedRenyiExp
                  have hsupp1 : SuppIncluded (1 : Matrix (Fin ((d ^ (n₀ + 1)) ^ 0)) (Fin ((d ^ (n₀ + 1)) ^ 0)) ℂ) 1 := by
                    refine ⟨fun h0 => ?_, by rw [matRpow_one_matrix, Matrix.mul_one, Matrix.mul_one]⟩
                    have h10 := congrFun (congrFun h0 ⟨0, by simp⟩) ⟨0, by simp⟩
                    simp at h10
                  simp only [hsupp1, ↓reduceIte]
                  change ((matRpow (matRpow (1 : Matrix (Fin ((d ^ (n₀ + 1)) ^ 0)) (Fin ((d ^ (n₀ + 1)) ^ 0)) ℂ)
                    (-((α - 1) / α) / 2) * 1 * matRpow 1 (-((α - 1) / α) / 2)) α).trace.re : EReal) = 1
                  rw [matRpow_one_matrix, Matrix.mul_one, Matrix.mul_one, matRpow_one_matrix]
                  simp only [Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one, Complex.one_re, EReal.coe_one]
              | succ k ih =>
                  simp only [kronListMat, pow_succ']
                  rw [sandwichedRenyiExp_reindexMat _ α
                    (kronMat_posSemidef (C.hblk_sub j hτ₀).1 (kronListMat_posSemidef k _ fun _ => (C.hblk_sub j hτ₀).1))
                    (kronMat_posSemidef ((H n₀).hB_sub hσ).1 (kronListMat_posSemidef k _ fun _ => ((H n₀).hB_sub hσ).1)),
                    sandwichedRenyiExp_kronMat hα
                    (C.hblk_sub j hτ₀) (hkl_dens k) ((H n₀).hB_sub hσ) (hkl_sub k), ih]
            -- Form `σ_N ∈ (H N).B` with `sandwichedRenyiExp α τ_p σ_N ≤ exp(r₀ c₀ (α - 1)) * (sandwichedRenyiExp α τ₀ σ) ^ m`!
            have hσ_N_ex : ∃ σ_N ∈ (H N).B,
                sandwichedRenyiExp α τ_p σ_N ≤
                  ((Real.exp ((r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) * (sandwichedRenyiExp α τ₀ σ) ^ m := by
              by_cases hr0_eq : r₀ = 0
              · have hidx : m * (n₀ + 1) - 1 = N := by omega
                set σ_N := reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hidx))
                  (reindexMat (finCongr (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel hmn_pos]))
                    (kronListMat m (fun _ => σ)))
                have hσ_N_mem : σ_N ∈ (H N).B := by
                  have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
                      M ∈ (H m₁).B → reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hm₁₂)) M ∈ (H m₂).B := by
                    rintro _ _ rfl M hM'; simpa [reindexMat] using hM'
                  exact htrans _ _ hidx _ hσm_mem
                refine ⟨σ_N, hσ_N_mem, ?_⟩
                rw [hr0_eq, Nat.cast_zero, zero_mul, zero_mul, Real.exp_zero, EReal.coe_one, one_mul]
                have hτr_eq : τr = 1 := by
                  have h1 := (C.hrem_sub j hτr).2
                  have hcard : d ^ r₀ = 1 := by rw [hr0_eq, pow_zero]
                  ext a b
                  have ha0 : a.val = 0 := by have hlt : a.val < d ^ r₀ := a.isLt; omega
                  have hb0 : b.val = 0 := by have hlt : b.val < d ^ r₀ := b.isLt; omega
                  have ha : a = ⟨0, by rw [hcard]; exact zero_lt_one⟩ := Fin.ext ha0
                  have hb : b = ⟨0, by rw [hcard]; exact zero_lt_one⟩ := Fin.ext hb0
                  subst ha hb
                  simp only [Matrix.trace, Matrix.diag] at h1
                  have hsum1 : ∑ i : Fin (d ^ r₀), τr i i = τr ⟨0, by rw [hcard]; exact zero_lt_one⟩ ⟨0, by rw [hcard]; exact zero_lt_one⟩ := by
                    rw [Finset.sum_eq_single ⟨0, by rw [hcard]; exact zero_lt_one⟩]
                    · intro i _ hi; exfalso; exact hi (Fin.ext (by have hlt : i.val < d ^ r₀ := i.isLt; omega))
                    · intro h; exact absurd (Finset.mem_univ _) h
                  rw [hsum1] at h1; simpa using h1
                have hσ_N_eq : σ_N = reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m (fun _ => σ)) (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ)) := by
                  ext i k
                  simp only [σ_N, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
                    Matrix.of_apply, Matrix.one_apply, finProdFinEquiv_symm_apply, finCongr_symm,
                    Fin.divNat, Fin.modNat]
                  have hpow0 : d ^ r₀ = 1 := by rw [hr0_eq, pow_zero]
                  have hmod : ∀ x : Fin ((d ^ (n₀ + 1)) ^ m * d ^ r₀),
                      (⟨x.val % d ^ r₀, Nat.mod_lt _ (by rw [hpow0]; exact zero_lt_one)⟩ : Fin (d ^ r₀)) =
                      ⟨0, by rw [hpow0]; exact zero_lt_one⟩ := fun x => by
                    apply Fin.ext; simp [hpow0, Nat.mod_one]
                  simp only [hmod, ↓reduceIte, mul_one]
                  congr 1
                  · apply Fin.ext; simp [finCongr, Equiv.coe_fn_mk, hpow0]
                  · apply Fin.ext; simp [finCongr, Equiv.coe_fn_mk, hpow0]
                simp only [τ_p]; rw [hσ_N_eq, hτr_eq]
                have h1_dens : (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) ∈ DensitySet (d ^ r₀) := by
                  refine ⟨Matrix.PosSemidef.one, ?_⟩
                  simp only [Matrix.trace_one, Fintype.card_fin, hr0_eq, pow_zero, Nat.cast_one]
                have h1_sub : (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) ∈ SubNormSet (d ^ r₀) :=
                  ⟨h1_dens.1, by rw [h1_dens.2, Complex.one_re]⟩
                rw [sandwichedRenyiExp_reindexMat _ α
                  (kronMat_posSemidef (kronListMat_posSemidef m _ fun _ => (C.hblk_sub j hτ₀).1) Matrix.PosSemidef.one)
                  (kronMat_posSemidef (kronListMat_posSemidef m _ fun _ => ((H n₀).hB_sub hσ).1) Matrix.PosSemidef.one),
                  sandwichedRenyiExp_kronMat hα (hkl_dens m) h1_dens (hkl_sub m) h1_sub, hsand_pow m]
                have h11 : sandwichedRenyiExp α (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) 1 = 1 := by
                  unfold sandwichedRenyiExp
                  have hpow0 : d ^ r₀ = 1 := by rw [hr0_eq, pow_zero]
                  have hsupp1 : SuppIncluded (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) 1 := by
                    refine ⟨fun h0 => ?_, by rw [matRpow_one_matrix, Matrix.mul_one, Matrix.mul_one]⟩
                    have h10 := congrFun (congrFun h0 ⟨0, by rw [hpow0]; exact zero_lt_one⟩) ⟨0, by rw [hpow0]; exact zero_lt_one⟩
                    simp at h10
                  simp only [hsupp1, ↓reduceIte]
                  change ((matRpow (matRpow (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ)
                    (-((α - 1) / α) / 2) * 1 * matRpow 1 (-((α - 1) / α) / 2)) α).trace.re : EReal) = 1
                  rw [matRpow_one_matrix, Matrix.mul_one, Matrix.mul_one, matRpow_one_matrix]
                  simp only [Matrix.trace_one, Fintype.card_fin, hpow0, Nat.cast_one, Complex.one_re, EReal.coe_one]
                rw [h11, mul_one]
              · have hr0_pos : 0 < r₀ := Nat.pos_of_ne_zero hr0_eq
                have hcomb := hB_primal (m * (n₀ + 1) - 1) (r₀ - 1) _ hσm_mem (H (r₀ - 1)).σ_ref (H (r₀ - 1)).hσ_mem
                have hidx : (m * (n₀ + 1) - 1) + (r₀ - 1) + 1 = N := by omega
                set σ_N := reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hidx))
                  (reindexMat (finPowAddSuccEquiv d (m * (n₀ + 1) - 1) (r₀ - 1))
                    (kronMat
                      (reindexMat (finCongr (by rw [← pow_mul, mul_comm, Nat.sub_add_cancel hmn_pos]))
                        (kronListMat m (fun _ => σ)))
                      (H (r₀ - 1)).σ_ref))
                have hσ_N_mem : σ_N ∈ (H N).B := by
                  have htrans : ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ = m₂) (M : Matrix (Fin (d ^ (m₁ + 1))) (Fin (d ^ (m₁ + 1))) ℂ),
                      M ∈ (H m₁).B → reindexMat (finCongr (congrArg (fun u => d ^ (u + 1)) hm₁₂)) M ∈ (H m₂).B := by
                    rintro _ _ rfl M hM'; simpa [reindexMat] using hM'
                  exact htrans _ _ hidx _ hcomb
                refine ⟨σ_N, hσ_N_mem, ?_⟩
                set σ_rem := reindexMat (finCongr (by rw [Nat.sub_add_cancel hr0_pos])) (H (r₀ - 1)).σ_ref
                have hσ_N_eq : σ_N = reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m (fun _ => σ)) σ_rem) := by
                  ext i k
                  simp only [σ_N, σ_rem, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
                    kronMat, Matrix.of_apply, finPowAddSuccEquiv, finCongr_symm,
                    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
                  have hpow : d ^ (r₀ - 1 + 1) = d ^ r₀ := by rw [Nat.sub_add_cancel hr0_pos]
                  congr 1
                  · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow]
                  · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow]
                have hσ_rem_sub : σ_rem ∈ SubNormSet (d ^ r₀) :=
                  ⟨reindexMat_posSemidef _ ((H (r₀ - 1)).hB_sub (H (r₀ - 1)).hσ_mem).1, by
                    rw [reindexMat_trace]; exact ((H (r₀ - 1)).hB_sub (H (r₀ - 1)).hσ_mem).2⟩
                rw [hσ_N_eq, sandwichedRenyiExp_reindexMat _ α
                  (kronMat_posSemidef (kronListMat_posSemidef m _ fun _ => (C.hblk_sub j hτ₀).1) (C.hrem_sub j hτr).1)
                  (kronMat_posSemidef (kronListMat_posSemidef m _ fun _ => ((H n₀).hB_sub hσ).1) hσ_rem_sub.1),
                  sandwichedRenyiExp_kronMat hα (hkl_dens m) (C.hrem_sub j hτr) (hkl_sub m) hσ_rem_sub,
                  hsand_pow m, mul_comm]
                -- Bound `sandwichedRenyiExp α τr σ_rem ≤ exp(r₀ c₀ (α - 1))`!
                have hrem_bd : sandwichedRenyiExp α τr σ_rem ≤ ((Real.exp ((r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) := by
                  have hσr_lb : ((Real.exp (-(r₀ : ℝ) * c₀) : ℝ) : ℂ) • (1 : Matrix (Fin (d ^ r₀)) (Fin (d ^ r₀)) ℂ) ≤ σ_rem := by
                    have hlb : ((Real.exp (-(r₀ : ℝ) * c₀) : ℝ) : ℂ) • 1 ≤ (H (r₀ - 1)).σ_ref := by
                      have h0 := (H (r₀ - 1)).hσ_lb
                      have hnat : ((r₀ - 1 + 1 : ℕ) : ℝ) = (r₀ : ℝ) := by exact_mod_cast Nat.sub_add_cancel hr0_pos
                      rwa [hnat] at h0
                    have hre := reindexMat_posSemidef (finCongr (by rw [Nat.sub_add_cancel hr0_pos])) (Matrix.le_iff.mp hlb)
                    rw [Matrix.le_iff]
                    have heq : σ_rem - ((Real.exp (-(r₀ : ℝ) * c₀) : ℝ) : ℂ) • 1 =
                        reindexMat (finCongr (by rw [Nat.sub_add_cancel hr0_pos]))
                          ((H (r₀ - 1)).σ_ref - ((Real.exp (-(r₀ : ℝ) * c₀) : ℝ) : ℂ) • 1) := by
                      ext i k; simp [σ_rem, reindexMat, Matrix.one_apply]
                    rwa [heq]
                  let H_rem : BlockHypothesis (d ^ r₀) r₀ c₀ :=
                    { A := {τr}
                      B := {σ_rem}
                      hn := hr0_pos
                      hD := by have := (H (r₀ - 1)).hD; rwa [Nat.sub_add_cancel hr0_pos] at this
                      hc₀ := hc₀
                      hA_sub := Set.singleton_subset_iff.mpr (C.hrem_sub j hτr)
                      hA_ne := Set.singleton_nonempty _
                      hA_conv := convex_singleton _
                      hA_comp := isCompact_singleton
                      hB_sub := Set.singleton_subset_iff.mpr hσ_rem_sub
                      hB_ne := Set.singleton_nonempty _
                      hB_conv := convex_singleton _
                      hB_comp := isCompact_singleton
                      σ_ref := σ_rem
                      hσ_mem := Set.mem_singleton _
                      hσ_lb := hσr_lb }
                  have hbd := (sandwichedRenyiExp_inf_bounds H_rem hα).2
                  have hinf_eq : (⨅ ρ' ∈ H_rem.A, ⨅ σ' ∈ H_rem.B, sandwichedRenyiExp α ρ' σ') =
                      sandwichedRenyiExp α τr σ_rem := by simp [H_rem]
                  rwa [hinf_eq] at hbd
                rw [mul_comm (sandwichedRenyiExp α τr σ_rem), mul_comm ((Real.exp ((r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal)]
                exact ereal_mul_le_mul_of_nonneg_left hrem_bd (by
                  exact pow_nonneg (by
                    unfold sandwichedRenyiExp; split_ifs
                    · exact EReal.coe_nonneg.mpr (by
                        have h := trReal_nonneg Matrix.PosSemidef.one
                          (matRpow_posSemidef (matRpow σ (-((α - 1) / α) / 2) * τ₀ * matRpow σ (-((α - 1) / α) / 2)) α)
                        rwa [trReal_one_left] at h)
                    · exact le_top) m)
            obtain ⟨σ_N, hσ_N_mem, hσ_N_bd⟩ := hσ_N_ex
            -- Now for every `δ > 0`, pick `ρ' ∈ (H N).A` with `ρ' ≤ exp(lb + δ) • τ_p`!
            have hinf_le_lb : (⨅ ρ' ∈ (H N).A, dMax ρ' τ_p) ≤ (lb : EReal) := by
              rw [hlb_coe]
              refine le_trans ?_ (le_iSup (f := fun j' => ⨆ τ' ∈ blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j') (C.K_rem j'),
                ⨅ ρ' ∈ (H N).A, dMax ρ' τ') j)
              exact le_iSup₂ (f := fun τ' (_ : τ' ∈ blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j) (C.K_rem j)) =>
                ⨅ ρ' ∈ (H N).A, dMax ρ' τ') τ_p hτ_p_mem
            have hcoe_pow : ∀ (x : ℝ) (k : ℕ), ((x : EReal) ^ k) = ((x ^ k : ℝ) : EReal) := by
              intro x k; induction k with
              | zero => simp
              | succ k ih => rw [pow_succ, pow_succ, ih, ← EReal.coe_mul]
            by_cases hsand_top : sandwichedRenyiExp α τ₀ σ = ⊤
            · have htop_pow : ∀ (k : ℕ), 0 < k → (⊤ : EReal) ^ k = ⊤ := by
                intro k hk; obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
                induction q with
                | zero => simp
                | succ q ih => rw [pow_succ, ih (Nat.succ_pos q)]; exact EReal.top_mul_top
              rw [hsand_top, htop_pow m hm_pos, EReal.mul_top_of_pos (EReal.coe_pos.mpr (Real.exp_pos _))]
              exact le_top
            · -- Both sides finite: let `δ → 0`!
              have hsand_nn : (0 : EReal) ≤ sandwichedRenyiExp α τ₀ σ := by
                unfold sandwichedRenyiExp; split_ifs
                · exact EReal.coe_nonneg.mpr (by
                    have hconj_psd : (matRpow σ (-((α - 1) / α) / 2) * τ₀ * matRpow σ (-((α - 1) / α) / 2)).PosSemidef := by
                      have h := (C.hblk_sub j hτ₀).1.conjTranspose_mul_mul_same (matRpow σ (-((α - 1) / α) / 2))
                      rwa [(matRpow_isHermitian σ _).eq] at h
                    have h := trReal_nonneg Matrix.PosSemidef.one
                      (matRpow_posSemidef (matRpow σ (-((α - 1) / α) / 2) * τ₀ * matRpow σ (-((α - 1) / α) / 2)) α)
                    rwa [trReal_one_left] at h)
                · exact le_top
              have hsand_coe : ((sandwichedRenyiExp α τ₀ σ).toReal : EReal) = sandwichedRenyiExp α τ₀ σ :=
                EReal.coe_toReal hsand_top (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hsand_nn))
              obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
              have hQ_coe : ((⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp α ρ' σ').toReal : EReal) =
                  (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp α ρ' σ') :=
                EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
                  (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))
              rw [← hQ_coe, ← hsand_coe, hcoe_pow, ← EReal.coe_mul, EReal.coe_le_coe_iff]
              -- For every `δ > 0`, `Q_N ≤ exp(α*(lb + δ) + r₀ c₀ (α - 1)) * (sand τ₀ σ)^m`!
              have hfor_δ : ∀ δ > 0, (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp α ρ' σ').toReal ≤
                  Real.exp (α * (lb + δ) + (r₀ : ℝ) * c₀ * (α - 1)) * (sandwichedRenyiExp α τ₀ σ).toReal ^ m := by
                intro δ hδ
                have hlt : (⨅ ρ' ∈ (H N).A, dMax ρ' τ_p) < ((lb + δ : ℝ) : EReal) :=
                  lt_of_le_of_lt hinf_le_lb (EReal.coe_lt_coe_iff.mpr (by linarith))
                rw [iInf_lt_iff] at hlt; obtain ⟨ρ', hlt⟩ := hlt
                rw [iInf_lt_iff] at hlt; obtain ⟨hρ', hlt⟩ := hlt
                unfold dMax at hlt
                rw [iInf_lt_iff] at hlt; obtain ⟨lam, hlt⟩ := hlt
                rw [iInf_lt_iff] at hlt; obtain ⟨hle_lam, hlam_lt⟩ := hlt
                have hlam_le : lam ≤ lb + δ := (EReal.coe_lt_coe_iff.mp hlam_lt).le
                have hρ_le : ρ' ≤ ((Real.exp (lb + δ) : ℝ) : ℂ) • τ_p := by
                  refine le_trans hle_lam ?_
                  rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
                  exact posSemidef_smul_real
                    (reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j hτ₀).1) (C.hrem_sub j hτr).1))
                    (sub_nonneg.mpr (Real.exp_le_exp.mpr hlam_le))
                have hmono := sandwichedRenyiExp_mono_left_scale hα ((H N).hA_sub hρ').1
                  (reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j hτ₀).1) (C.hrem_sub j hτr).1))
                  ((H N).hB_sub hσ_N_mem).1 hρ_le
                have hchain : (⨅ ρ₁ ∈ (H N).A, ⨅ σ₁ ∈ (H N).B, sandwichedRenyiExp α ρ₁ σ₁) ≤
                    ((Real.exp (α * (lb + δ) + (r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) *
                      (sandwichedRenyiExp α τ₀ σ) ^ m := by
                  calc (⨅ ρ₁ ∈ (H N).A, ⨅ σ₁ ∈ (H N).B, sandwichedRenyiExp α ρ₁ σ₁)
                      ≤ sandwichedRenyiExp α ρ' σ_N := le_trans (iInf₂_le ρ' hρ') (iInf₂_le σ_N hσ_N_mem)
                    _ ≤ ((Real.exp (α * (lb + δ)) : ℝ) : EReal) * sandwichedRenyiExp α τ_p σ_N := hmono
                    _ ≤ ((Real.exp (α * (lb + δ)) : ℝ) : EReal) *
                        (((Real.exp ((r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) * (sandwichedRenyiExp α τ₀ σ) ^ m) :=
                        ereal_mul_le_mul_of_nonneg_left hσ_N_bd (EReal.coe_nonneg.mpr (Real.exp_pos _).le)
                    _ = ((Real.exp (α * (lb + δ) + (r₀ : ℝ) * c₀ * (α - 1)) : ℝ) : EReal) *
                        (sandwichedRenyiExp α τ₀ σ) ^ m := by
                        rw [← mul_assoc, ← EReal.coe_mul, ← Real.exp_add]
                rwa [← hQ_coe, ← hsand_coe, hcoe_pow, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hchain
              have htend : Filter.Tendsto (fun k : ℕ =>
                  Real.exp (α * (lb + 1 / ((k : ℝ) + 1)) + (r₀ : ℝ) * c₀ * (α - 1)) *
                    (sandwichedRenyiExp α τ₀ σ).toReal ^ m)
                  Filter.atTop (nhds (Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) *
                    (sandwichedRenyiExp α τ₀ σ).toReal ^ m)) := by
                have h0 : Filter.Tendsto (fun k : ℕ => lb + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds lb) := by
                  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
                exact (Real.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul h0).add tendsto_const_nhds)).mul tendsto_const_nhds
              exact ge_of_tendsto htend (Eventually.of_forall fun k => hfor_δ (1 / ((k : ℝ) + 1)) (by positivity))
          -- Construct `H_blk : BlockHypothesis (d ^ (n₀ + 1)) (n₀ + 1) c₀` with `A = C.K_blk j`, `B = (H n₀).B`!
          let H_blk : BlockHypothesis (d ^ (n₀ + 1)) (n₀ + 1) c₀ :=
            { A := C.K_blk j
              B := (H n₀).B
              hn := (H n₀).hn
              hD := (H n₀).hD
              hc₀ := (H n₀).hc₀
              hA_sub := C.hblk_sub j
              hA_ne := C.hblk_ne j
              hA_conv := C.hblk_conv j
              hA_comp := C.hblk_comp j
              hB_sub := (H n₀).hB_sub
              hB_ne := (H n₀).hB_ne
              hB_conv := (H n₀).hB_conv
              hB_comp := (H n₀).hB_comp
              σ_ref := (H n₀).σ_ref
              hσ_mem := (H n₀).hσ_mem
              hσ_lb := (H n₀).hσ_lb }
          -- By `hd_sand_le`, `Q_N ≤ exp(α * lb + r₀ c₀ (α - 1)) * Q_blk ^ m`!
          obtain ⟨hQ1_N, hQe_N⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
          obtain ⟨hQ1_b, hQe_b⟩ := sandwichedRenyiExp_inf_bounds H_blk hα
          set QN := ⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp α ρ' σ'
          set Qb := ⨅ τ₀ ∈ H_blk.A, ⨅ σ ∈ H_blk.B, sandwichedRenyiExp α τ₀ σ
          have hQN_coe : (QN.toReal : EReal) = QN :=
            EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQe_N (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1_N))
          have hQb_coe : (Qb.toReal : EReal) = Qb :=
            EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hQe_b (EReal.coe_lt_top _)))
              (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1_b))
          have hQN_ge1 : 1 ≤ QN.toReal := by rw [← EReal.coe_le_coe_iff, hQN_coe]; exact hQ1_N
          have hQb_ge1 : 1 ≤ Qb.toReal := by rw [← EReal.coe_le_coe_iff, hQb_coe]; exact hQ1_b
          have hQ_ineq : QN.toReal ≤ Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) * Qb.toReal ^ m := by
            -- For every `δ > 0`, pick `τ₀, σ` with `sandwichedRenyiExp α τ₀ σ < Qb.toReal + δ`!
            refine le_of_forall_pos_le_add fun δ' hδ' => ?_
            -- Wait: `x ↦ exp(...) * x^m` is continuous at `Qb.toReal`, so pick `δ > 0` small!
            have hcont : Filter.Tendsto (fun k : ℕ => Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) *
                (Qb.toReal + 1 / ((k : ℝ) + 1)) ^ m) Filter.atTop
                (nhds (Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) * Qb.toReal ^ m)) := by
              have h0 : Filter.Tendsto (fun k : ℕ => Qb.toReal + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds Qb.toReal) := by
                simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              exact tendsto_const_nhds.mul (h0.pow m)
            have hfor_k : ∀ k : ℕ, QN.toReal ≤ Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) *
                (Qb.toReal + 1 / ((k : ℝ) + 1)) ^ m := fun k => by
              have hlt : Qb < ((Qb.toReal + 1 / ((k : ℝ) + 1) : ℝ) : EReal) :=
                calc Qb = (Qb.toReal : EReal) := hQb_coe.symm
                  _ < _ := EReal.coe_lt_coe_iff.mpr (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
              rw [iInf_lt_iff] at hlt; obtain ⟨τ₀, hlt⟩ := hlt
              rw [iInf_lt_iff] at hlt; obtain ⟨hτ₀, hlt⟩ := hlt
              rw [iInf_lt_iff] at hlt; obtain ⟨σ, hlt⟩ := hlt
              rw [iInf_lt_iff] at hlt; obtain ⟨hσ, hs⟩ := hlt
              have hle1 := hd_sand_le τ₀ hτ₀ σ hσ
              have hnn : (0 : EReal) ≤ sandwichedRenyiExp α τ₀ σ := by
                unfold sandwichedRenyiExp; split_ifs
                · exact EReal.coe_nonneg.mpr (by
                    have hconj_psd : (matRpow σ (-((α - 1) / α) / 2) * τ₀ * matRpow σ (-((α - 1) / α) / 2)).PosSemidef := by
                      have h := (C.hblk_sub j hτ₀).1.conjTranspose_mul_mul_same (matRpow σ (-((α - 1) / α) / 2))
                      rwa [(matRpow_isHermitian σ _).eq] at h
                    have h := trReal_nonneg Matrix.PosSemidef.one
                      (matRpow_posSemidef (matRpow σ (-((α - 1) / α) / 2) * τ₀ * matRpow σ (-((α - 1) / α) / 2)) α)
                    rwa [trReal_one_left] at h)
                · exact le_top
              have hpow_le : (sandwichedRenyiExp α τ₀ σ) ^ m ≤ (((Qb.toReal + 1 / ((k : ℝ) + 1)) ^ m : ℝ) : EReal) := by
                have hcoe_p : ∀ (x : ℝ) (q : ℕ), ((x : EReal) ^ q) = ((x ^ q : ℝ) : EReal) := by
                  intro x q; induction q with
                  | zero => simp
                  | succ q ih => rw [pow_succ, pow_succ, ih, ← EReal.coe_mul]
                rw [← hcoe_p]
                exact pow_le_pow_left₀ hnn hs.le m
              have hchain : QN ≤ ((Real.exp (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) *
                  (Qb.toReal + 1 / ((k : ℝ) + 1)) ^ m : ℝ) : EReal) := by
                rw [EReal.coe_mul]
                exact le_trans hle1 (ereal_mul_le_mul_of_nonneg_left hpow_le (EReal.coe_nonneg.mpr (Real.exp_pos _).le))
              rwa [← hQN_coe, EReal.coe_le_coe_iff] at hchain
            linarith [ge_of_tendsto hcont (Eventually.of_forall hfor_k)]
          -- Take `log` of `hQ_ineq` and combine with `theorem1_part2_sand_meas_lip H_blk`!
          have hlog_Q := Real.log_le_log (by linarith) hQ_ineq
          rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos (by linarith) m).ne', Real.log_exp, Real.log_pow] at hlog_Q
          have ht_d_N : t * ((N + 1 : ℕ) : ℝ) * dAlphaN (H N) α = Real.log QN.toReal / α := by
            unfold dAlphaN; simp only [QN]
            have hN_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
            have hα_ne : α ≠ 0 := by linarith
            have hα1_ne : α - 1 ≠ 0 := by linarith
            rw [← ht_eq]; field_simp [hN_ne, hα_ne, hα1_ne]
          have ht_d_b : t * ((n₀ + 1 : ℕ) : ℝ) * dAlphaN H_blk α = Real.log Qb.toReal / α := by
            unfold dAlphaN; simp only [Qb]
            have hn_ne : ((n₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀)
            have hα_ne : α ≠ 0 := by linarith
            have hα1_ne : α - 1 ≠ 0 := by linarith
            rw [← ht_eq]; field_simp [hn_ne, hα_ne, hα1_ne]
          have hdiv_α := div_le_div_of_nonneg_right hlog_Q (by linarith : (0 : ℝ) ≤ α)
          rw [add_div, ← ht_d_N] at hdiv_α
          have hterm1 : (α * lb + (r₀ : ℝ) * c₀ * (α - 1)) / α ≤ lb + (r₀ : ℝ) * c₀ := by
            have hα_pos : 0 < α := by linarith
            rw [div_le_iff₀ hα_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) r₀, hc₀]
          have hterm2 : (m : ℝ) * Real.log Qb.toReal / α = (m : ℝ) * (t * ((n₀ + 1 : ℕ) : ℝ) * dAlphaN H_blk α) := by
            rw [ht_d_b]; ring
          -- Also `m * (n₀ + 1) ≤ N + 1` and `dAlphaN (H N) α ≥ 0`!
          have hdN_nn : 0 ≤ dAlphaN (H N) α := by
            unfold dAlphaN; exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (Real.log_nonneg hQN_ge1)
          have hmn_le_N : ((m * (n₀ + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m * (n₀ + 1) ≤ N + 1)
          have hstep3_d : t * dAlphaN (H N) α ≤ (lb + (r₀ : ℝ) * c₀) / ((m * (n₀ + 1) : ℕ) : ℝ) + t * dAlphaN H_blk α := by
            have hmn_pos' : (0 : ℝ) < ((m * (n₀ + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hmn_pos
            -- Multiply by `m * (n₀ + 1)` directly!
            have h1 : t * ((m * (n₀ + 1) : ℕ) : ℝ) * dAlphaN (H N) α ≤ t * ((N + 1 : ℕ) : ℝ) * dAlphaN (H N) α :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmn_le_N ht.1.le) hdN_nn
            have h2 : t * ((m * (n₀ + 1) : ℕ) : ℝ) * dAlphaN (H N) α ≤
                (lb + (r₀ : ℝ) * c₀) + ((m * (n₀ + 1) : ℕ) : ℝ) * (t * dAlphaN H_blk α) := by
              have hcast : ((m * (n₀ + 1) : ℕ) : ℝ) = (m : ℝ) * ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_mul _ _
              rw [hterm2] at hdiv_α; linarith [show (m : ℝ) * (t * ((n₀ + 1 : ℕ) : ℝ) * dAlphaN H_blk α) =
                ((m * (n₀ + 1) : ℕ) : ℝ) * (t * dAlphaN H_blk α) by rw [hcast]; ring]
            have hdiv := div_le_div_of_nonneg_right h2 hmn_pos'.le
            rw [add_div, mul_div_cancel_left₀ _ hmn_pos'.ne'] at hdiv
            have hlhs : t * ((m * (n₀ + 1) : ℕ) : ℝ) * dAlphaN (H N) α / ((m * (n₀ + 1) : ℕ) : ℝ) = t * dAlphaN (H N) α := by
              field_simp [hmn_pos'.ne']
            rwa [hlhs] at hdiv
          -- Now apply `theorem1_part2_sand_meas_lip H_blk` (`t * dAlphaN H_blk α ≤ phiN H_blk t + log(4 v_n) / (n₀ + 1)`)!
          have hpinch := (theorem1_part2_sand_meas_lip H_blk).1 t ht
          have hphi_eq : phiN H_blk t = blockPhi (n₀ + 1) (C.K_blk j) (H n₀).B t := by
            unfold phiN blockPhi minAccept
            have hA : H_blk.A = C.K_blk j := rfl
            have hB : H_blk.B = (H n₀).B := rfl
            rw [hA, hB]
            have hset_eq : (fun ω => sInf (trReal (matRpow ω t) '' C.K_blk j)) '' posPolar (H n₀).B =
                (fun ω => sInf ((fun τ => trReal τ (matRpow ω t)) '' C.K_blk j)) '' posPolar (H n₀).B := by
              congr 1; ext ω; congr 1; ext y; constructor
              · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, trReal_comm _ _⟩
              · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, hτ, trReal_comm _ _⟩
            rw [hset_eq]
          rw [hphi_eq] at hpinch
          linarith
        -- Step 4: Acceptance lower bound for every `ρ ∈ (H N).A`!
        set E_tot : ℝ := finiteSandHoeffding (H N) r + ε_tol +
          Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ)
        set acc_lb : ℝ := (M : ℝ)⁻¹ * Real.exp (-lf - (r₀ : ℝ) * r -
          ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀)
        have hacc_all : ∀ ρ ∈ (H N).A, acc_lb ≤ trReal T_N ρ := by
          intro ρ hρ
          -- For every `δ > 0`, pick `τ ∈ convexHull (⋃ j, blockProdSet ... j)` with `τ ≤ exp(lf + δ) • ρ`!
          have hfor_δ : ∀ δ > 0, Real.exp (-δ) * acc_lb ≤ trReal T_N ρ := fun δ hδ => by
            have hinf_le : (⨅ τ ∈ convexHull ℝ (⋃ j : Fin M,
                blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j) (C.K_rem j)), dMax τ ρ) ≤ (lf : EReal) := by
              rw [hlf_coe]; unfold lFwd
              exact le_iSup₂ (f := fun ρ' (_ : ρ' ∈ (H N).A) =>
                ⨅ τ ∈ convexHull ℝ (⋃ j : Fin M, blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j) (C.K_rem j)), dMax τ ρ') ρ hρ
            have hlt : (⨅ τ ∈ convexHull ℝ (⋃ j : Fin M,
                blockProdSet d (n₀ + 1) m r₀ hdiv (C.K_blk j) (C.K_rem j)), dMax τ ρ) < ((lf + δ : ℝ) : EReal) :=
              lt_of_le_of_lt hinf_le (EReal.coe_lt_coe_iff.mpr (by linarith))
            rw [iInf_lt_iff] at hlt; obtain ⟨τ, hlt⟩ := hlt
            rw [iInf_lt_iff] at hlt; obtain ⟨hτ, hlt⟩ := hlt
            unfold dMax at hlt
            rw [iInf_lt_iff] at hlt; obtain ⟨lam, hlt⟩ := hlt
            rw [iInf_lt_iff] at hlt; obtain ⟨hle_lam, hlam_lt⟩ := hlt
            have hlam_le : lam ≤ lf + δ := (EReal.coe_lt_coe_iff.mp hlam_lt).le
            have hτ_le : τ ≤ ((Real.exp (lf + δ) : ℝ) : ℂ) • ρ := by
              refine le_trans hle_lam ?_
              rw [Matrix.le_iff, ← sub_smul, ← Complex.ofReal_sub]
              exact posSemidef_smul_real ((H N).hA_sub hρ).1 (sub_nonneg.mpr (Real.exp_le_exp.mpr hlam_le))
            -- Lower bound `trReal T_N τ` on the convex hull via `convexHull_min`!
            set gen_lb : ℝ := (M : ℝ)⁻¹ * Real.exp (-(r₀ : ℝ) * r - ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀)
            have hconv_lb : Convex ℝ { M' : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ | gen_lb ≤ trReal T_N M' } := by
              intro A hA B hB a b ha hb hab
              show gen_lb ≤ trReal T_N (a • A + b • B)
              have hsmul : ∀ (c : ℝ) (X : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ), c • X = ((c : ℝ) : ℂ) • X := fun _ _ => rfl
              rw [trReal_add_right, hsmul a A, hsmul b B, trReal_smul_right, trReal_smul_right]
              calc gen_lb = a * gen_lb + b * gen_lb := by linear_combination -gen_lb * hab
                _ ≤ a * trReal T_N A + b * trReal T_N B :=
                    add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
            have htr_τ : gen_lb ≤ trReal T_N τ := by
              refine convexHull_min ?_ hconv_lb hτ
              rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
              show gen_lb ≤ trReal T_N _
              -- `trReal T_N τ_p ≥ M⁻¹ * trReal (T_N_j j) τ_p`!
              have h1 : (M : ℝ)⁻¹ * trReal (T_N_j j)
                  (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m τ_seq) τ_rem)) ≤
                  trReal T_N (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m τ_seq) τ_rem)) := by
                simp only [T_N, trReal_smul_left]
                have hsum : trReal (∑ j' : Fin M, T_N_j j')
                    (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                      (kronMat (kronListMat m τ_seq) τ_rem)) =
                    ∑ j' : Fin M, trReal (T_N_j j')
                      (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                        (kronMat (kronListMat m τ_seq) τ_rem)) := by
                  simp only [trReal, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
                rw [hsum]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact Finset.single_le_sum (fun j' _ => trReal_nonneg (hT_N_j_eff j').1
                  (reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1)
                    (C.hrem_sub j hτ_rem).1))) (Finset.mem_univ j)
              -- Evaluate `trReal (T_N_j j) τ_p = exp(-r₀ r) * trReal (T_blk j) (kronListMat m τ_seq)`!
              have h2 : trReal (T_N_j j)
                  (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m τ_seq) τ_rem)) =
                  Real.exp (-(r₀ : ℝ) * r) * trReal (T_blk j)
                    (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel hmn_pos]))
                      (kronListMat m τ_seq)) := by
                have hre_τ : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, hdiv]))
                    (kronMat (kronListMat m τ_seq) τ_rem) =
                    reindexMat (finCongr (by rw [← pow_add, Nat.sub_add_cancel hmn_pos, hdiv] :
                        d ^ (m * (n₀ + 1) - 1 + 1) * d ^ r₀ = d ^ (N + 1)))
                      (kronMat (reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), Nat.sub_add_cancel hmn_pos]))
                        (kronListMat m τ_seq)) τ_rem) := by
                  ext a b
                  simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
                    Matrix.of_apply, finCongr_symm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]
                  congr 1
                rw [hre_τ]; simp only [T_N_j, reindexMat_trReal]
                rw [kronMat_trReal (hT_blk_eff j).1.isHermitian
                  (reindexMat_posSemidef _ (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1)).isHermitian
                  (posSemidef_smul_real Matrix.PosSemidef.one (Real.exp_pos _).le).isHermitian
                  (C.hrem_sub j hτ_rem).1.isHermitian]
                rw [trReal_smul_left, trReal_one_left, (C.hrem_sub j hτ_rem).2, Complex.one_re, mul_one, mul_comm]
              -- Apply `hT_blk_acc j` and `hH_blk_le j`!
              have h3 := hT_blk_acc j _ (subset_convexHull ℝ _ ⟨τ_seq, hτ_seq, rfl⟩)
              have h4 : Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀) ≤
                  Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * (blockHoeffding (n₀ + 1) (C.K_blk j) (H n₀).B r + ε_tol)) := by
                apply Real.exp_le_exp.mpr
                have hHb := hH_blk_le j
                have hmn_pos' : (0 : ℝ) < ((m * (n₀ + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr hmn_pos
                have hmul := mul_le_mul_of_nonneg_left hHb hmn_pos'.le
                have hsimp : ((m * (n₀ + 1) : ℕ) : ℝ) * ((lb + (r₀ : ℝ) * c₀) / ((m * (n₀ + 1) : ℕ) : ℝ)) =
                    lb + (r₀ : ℝ) * c₀ := mul_div_cancel₀ _ hmn_pos'.ne'
                simp only [E_tot]; nlinarith
              refine le_trans ?_ h1
              rw [h2]; simp only [gen_lb]
              have h5 : Real.exp (-(r₀ : ℝ) * r - ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀) =
                  Real.exp (-(r₀ : ℝ) * r) * Real.exp (-((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [h5]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_trans h4 h3) (Real.exp_pos _).le) (by positivity)
            have htr_ρ := trReal_mono_right hT_N_eff.1 hτ_le
            rw [trReal_smul_right] at htr_ρ
            have hmul := mul_le_mul_of_nonneg_left (le_trans htr_τ htr_ρ) (Real.exp_pos (-(lf + δ))).le
            have hrhs_eq : Real.exp (-(lf + δ)) * (Real.exp (lf + δ) * trReal T_N ρ) = trReal T_N ρ := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            rw [hrhs_eq] at hmul
            refine le_trans ?_ hmul
            simp only [acc_lb, gen_lb]
            have heq : Real.exp (-δ) * ((M : ℝ)⁻¹ * Real.exp (-lf - (r₀ : ℝ) * r - ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀)) =
                Real.exp (-(lf + δ)) * ((M : ℝ)⁻¹ * Real.exp (-(r₀ : ℝ) * r - ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀)) := by
              rw [mul_left_comm (Real.exp (-δ)), mul_left_comm (Real.exp (-(lf + δ))), ← Real.exp_add, ← Real.exp_add]
              congr 2; ring
            exact le_of_eq heq
          -- Let `δ ↓ 0`!
          have htend : Filter.Tendsto (fun k : ℕ => Real.exp (-(1 / ((k : ℝ) + 1))) * acc_lb)
              Filter.atTop (nhds acc_lb) := by
            have h0 : Filter.Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1))) Filter.atTop (nhds 0) := by
              simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
            simpa [Real.exp_zero, Function.comp_def] using
              (Real.continuous_exp.continuousAt.tendsto.comp h0).mul tendsto_const_nhds
          exact le_of_tendsto htend (Eventually.of_forall fun k => hfor_δ (1 / ((k : ℝ) + 1)) (by positivity))
        -- Hence `acc_lb ≤ optDetectProb (H N).A (H N).B (N + 1) r`, so `s N r ≤ -log(acc_lb) / (N + 1)`!
        have hmin_ge : acc_lb ≤ minAccept (H N).A T_N :=
          le_csInf ((H N).hA_ne.image _) (by rintro _ ⟨ρ, hρ, rfl⟩; exact hacc_all ρ hρ)
        obtain ⟨_, _, _, hp_eq, hp_pos, hp_max⟩ := (H N).optDetectProb_attained r
        have hopt_ge : acc_lb ≤ optDetectProb (H N).A (H N).B (N + 1) r := by
          rw [hp_eq]; exact le_trans hmin_ge (hp_max T_N hT_N_eff hT_N_mu)
        have hacc_pos : 0 < acc_lb := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hM)) (Real.exp_pos _)
        have hlog := Real.log_le_log hacc_pos hopt_ge
        simp only [s, finiteExp]
        have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
        rw [div_le_iff₀ hN_pos]
        have hlog_acc : Real.log acc_lb = -Real.log (M : ℝ) - lf - (r₀ : ℝ) * r -
            ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot - lb - (r₀ : ℝ) * c₀ := by
          simp only [acc_lb, Real.log_mul (inv_pos.mpr (Nat.cast_pos.mpr hM)).ne' (Real.exp_pos _).ne',
            Real.log_inv, Real.log_exp]; ring
        have hEtot_nn : 0 ≤ E_tot := by
          have hv1 : (1 : ℝ) ≤ 4 * (v_n (n₀ + 1) c₀ : ℝ) := by
            have : (1 : ℕ) ≤ v_n (n₀ + 1) c₀ := by unfold v_n; omega
            have : (1 : ℝ) ≤ (v_n (n₀ + 1) c₀ : ℝ) := Nat.one_le_cast.mpr this
            linarith
          have hlogv : 0 ≤ Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) :=
            div_nonneg (Real.log_nonneg hv1) (Nat.cast_nonneg _)
          linarith [hHN_nonneg N, hε_tol]
        have hmn_le_N : ((m * (n₀ + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m * (n₀ + 1) ≤ N + 1)
        have hr₀_le : (r₀ : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast hr₀_lt.le
        have hdiv_cancel : ((Real.log (M : ℝ) + lf + lb) / ((N + 1 : ℕ) : ℝ) +
            (finiteSandHoeffding (H N) r +
              (ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
                (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ)))) * ((N + 1 : ℕ) : ℝ) =
            (Real.log (M : ℝ) + lf + lb) + ((N + 1 : ℕ) : ℝ) * E_tot + ((n₀ + 1 : ℕ) : ℝ) * (r + c₀) := by
          simp only [E_tot]; field_simp [hN_pos.ne']; ring
        rw [hdiv_cancel]
        have h1 : ((m * (n₀ + 1) : ℕ) : ℝ) * E_tot ≤ ((N + 1 : ℕ) : ℝ) * E_tot :=
          mul_le_mul_of_nonneg_right hmn_le_N hEtot_nn
        have h2 : (r₀ : ℝ) * (r + c₀) ≤ ((n₀ + 1 : ℕ) : ℝ) * (r + c₀) :=
          mul_le_mul_of_nonneg_right hr₀_le (by linarith)
        linarith
      -- Take `iInf` over `M > 0` and `C`!
      have hinf_step : (s N r : EReal) -
          ((finiteSandHoeffding (H N) r +
            (ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
              (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ)) : ℝ) : EReal) ≤
          finiteCovDefect (fun k => (H k).A) n₀ N := by
        refine le_iInf₂ fun M hM => le_iInf fun C => ?_
        have h := hstep M hM C
        rw [← EReal.coe_sub]
        have hsub : ∀ (a b : ℝ) (x : EReal), (a : EReal) ≤ x + (b : EReal) → ((a - b : ℝ) : EReal) ≤ x := by
          intro a b x hax
          cases x using EReal.rec with
          | bot => simp at hax
          | top => exact le_top
          | coe y =>
              rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hax
              rw [EReal.coe_le_coe_iff]; linarith
        exact hsub _ _ _ h
      -- Add back the finite real term!
      cases hdef : finiteCovDefect (fun k => (H k).A) n₀ N using EReal.rec with
      | bot =>
          rw [hdef] at hinf_step; rw [← EReal.coe_sub] at hinf_step
          exact absurd hinf_step (not_le.mpr (EReal.bot_lt_coe _))
      | top => simp
      | coe y =>
          rw [hdef, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hinf_step
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
    -- Take `Filter.limsup` as `N → ∞`!
    -- Since `(n₀ + 1) * (r + c₀) / (N + 1) → 0`, pass to `limsup`!
    have hlim_err : Filter.Tendsto (fun N : ℕ =>
        ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
          (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ))
        Filter.atTop (nhds (ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ))) := by
      have h0 : Filter.Tendsto (fun N : ℕ => (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using tendsto_const_nhds.add h0
    -- Use `EReal.limsup_add_le` (or direct `limsup_le` via `∀ y > RHS, ∀ᶠ N, s N r ≤ y`)!
    set L_H : ℝ := Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop
    set L_cov : EReal := Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop
    set c_err : ℝ := ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ)
    cases hLcov : L_cov using EReal.rec with
    | bot =>
        -- Impossible since `finiteCovDefect ≥ 0`!
        exfalso
        have hge0 : (0 : EReal) ≤ L_cov := by
          refine le_trans (le_of_eq (tendsto_const_nhds (x := (0 : EReal)) (f := (Filter.atTop : Filter ℕ))).limsup_eq.symm) ?_
          refine Filter.limsup_le_limsup (Eventually.of_forall fun N => le_iInf₂ fun M hM => le_iInf fun C => ?_)
          refine EReal.div_nonneg (add_nonneg (add_nonneg (EReal.coe_nonneg.mpr (Real.log_nonneg (Nat.one_le_cast.mpr hM))) ?_) ?_)
            (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
          · obtain ⟨ρ₀, hρ₀⟩ := (H N).hA_ne
            refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ (H N).A) => _) ρ₀ hρ₀)
            refine le_iInf₂ fun τ hτ => dMax_nonneg ?_ ((H N).hA_sub hρ₀)
            have hconv_D : Convex ℝ (DensitySet (d ^ (N + 1))) := by
              intro A hA B hB a b ha hb hab
              refine ⟨(posSemidef_smul_real hA.1 ha).add (posSemidef_smul_real hB.1 hb), ?_⟩
              have hsmul : ∀ (c : ℝ) (M : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ), c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
              rw [Matrix.trace_add, hsmul a A, hsmul b B, Matrix.trace_smul, Matrix.trace_smul,
                hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
            refine convexHull_min ?_ hconv_D hτ
            rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
            refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1) (C.hrem_sub j hτ_rem).1), ?_⟩
            rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hτ_rem).2, mul_one]
            have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
                (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
              intro k; induction k with
              | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
              | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
            exact htr_list _ τ_seq fun i => (C.hblk_sub j (hτ_seq i)).2
          · let j₀ : Fin M := ⟨0, hM⟩; obtain ⟨τ₀, hτ₀⟩ := C.hblk_ne j₀; obtain ⟨τr, hτr⟩ := C.hrem_ne j₀
            set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
              (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => τ₀)) τr)
            have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
                (div_mul_add_mod_eq (N + 1) (n₀ + 1)) (C.K_blk j₀) (C.K_rem j₀) :=
              ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
            refine le_trans ?_ (le_iSup (f := fun j => _) j₀)
            refine le_trans ?_ (le_iSup₂ (f := fun τ (_ : τ ∈ _) => _) τ_p hτ_p_mem)
            refine le_iInf₂ fun ρ' hρ' => dMax_nonneg ((H N).hA_sub hρ') ?_
            refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j₀ hτ₀).1) (C.hrem_sub j₀ hτr).1), ?_⟩
            rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j₀ hτr).2, mul_one]
            have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
                (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
              intro k; induction k with
              | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
              | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
            exact htr_list _ _ fun _ => (C.hblk_sub j₀ hτ₀).2
        rw [hLcov] at hge0; exact not_lt.mpr hge0 (EReal.bot_lt_coe 0)
    | top => simp
    | coe y =>
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        -- Eventually `H_N^{sand} < L_H + δ/3`, `finiteCovDefect < y + δ/3`, `err < c_err + δ/3`, and `m₀*(n₀+1) ≤ N+1`!
        have hev1 : ∀ᶠ N in Filter.atTop, finiteSandHoeffding (H N) r < L_H + δ / 3 :=
          Filter.eventually_lt_of_limsup_lt (by linarith) (isBoundedUnder_of ⟨max r 0, hHN_ub⟩)
        have hev2 : ∀ᶠ N in Filter.atTop, finiteCovDefect (fun k => (H k).A) n₀ N < ((y + δ / 3 : ℝ) : EReal) :=
          Filter.eventually_lt_of_limsup_lt (by change L_cov < _; rw [hLcov, EReal.coe_lt_coe_iff]; linarith)
        have hev3 : ∀ᶠ N in Filter.atTop,
            ε_tol + Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) +
              (((n₀ + 1 : ℕ) : ℝ) * (r + c₀)) / ((N + 1 : ℕ) : ℝ) < c_err + δ / 3 :=
          (tendsto_order.mp hlim_err).2 (c_err + δ / 3) (by linarith)
        have hev4 : ∀ᶠ N in Filter.atTop, m₀ * (n₀ + 1) ≤ N + 1 :=
          Filter.eventually_atTop.mpr ⟨m₀ * (n₀ + 1), fun N hN => by omega⟩
        have hev_all : ∀ᶠ N in Filter.atTop, s N r ≤ L_H + y + c_err + δ := by
          filter_upwards [hev1, hev2, hev3, hev4] with N h1 h2 h3 h4
          have h5 := hfin_N N h4
          have h6 : (s N r : EReal) ≤ ((L_H + y + c_err + δ : ℝ) : EReal) := by
            calc (s N r : EReal)
                ≤ (finiteSandHoeffding (H N) r : EReal) + finiteCovDefect (fun k => (H k).A) n₀ N + _ := h5
              _ ≤ ((L_H + δ / 3 : ℝ) : EReal) + ((y + δ / 3 : ℝ) : EReal) + ((c_err + δ / 3 : ℝ) : EReal) :=
                  add_le_add (add_le_add (EReal.coe_le_coe_iff.mpr h1.le) h2.le) (EReal.coe_le_coe_iff.mpr h3.le)
              _ = ((L_H + y + c_err + δ : ℝ) : EReal) := by
                  rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
          exact EReal.coe_le_coe_iff.mp h6
        exact Filter.limsup_le_of_le (isCoboundedUnder_le_of_le _ fun N => ((H N).lemma1_basic_sn.2.1 r).1) hev_all
  -- Finally let `ε_tol ↓ 0` and take `Filter.liminf` as `n₀ → ∞`!
  -- Note `log(4 v_n (n₀ + 1) c₀) / (n₀ + 1) → 0` as `n₀ → ∞`!
  have hlogv_tend : Filter.Tendsto (fun n₀ : ℕ => Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := tendsto_log_v_n_div c₀ hc₀
  -- Eliminate `ε_tol > 0` for each `n₀`, then take `liminf_{n₀}`!
  have hno_eps : ∀ n₀ : ℕ, (upperExp s r : EReal) ≤
      ((Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop : ℝ) : EReal) +
      Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop +
      ((Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    intro n₀
    set L_c := Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop
    cases hLc : L_c using EReal.rec with
    | top => simp
    | bot =>
        have h1 := hmain_n0 n₀ 1 zero_lt_one
        rw [show Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop = ⊥ from hLc] at h1
        simp at h1
    | coe y =>
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h1 := hmain_n0 n₀ ε hε
        rw [show Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop = (y : EReal) from hLc,
          ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
  -- Pass to `liminf` over `n₀`!
  set L_H : ℝ := Filter.limsup (fun N => finiteSandHoeffding (H N) r) Filter.atTop
  cases hD : deltaCov (fun N => (H N).A) using EReal.rec with
  | top => exact absurd hD hcov_top
  | bot =>
      exfalso
      have hge0 : (0 : EReal) ≤ deltaCov (fun N => (H N).A) := by
        refine le_trans (le_of_eq (tendsto_const_nhds (x := (0 : EReal)) (f := (Filter.atTop : Filter ℕ))).liminf_eq.symm) ?_
        refine Filter.liminf_le_liminf (Eventually.of_forall fun n₀ => ?_)
        refine le_trans (le_of_eq (tendsto_const_nhds (x := (0 : EReal)) (f := (Filter.atTop : Filter ℕ))).limsup_eq.symm) ?_
        refine Filter.limsup_le_limsup (Eventually.of_forall fun N => le_iInf₂ fun M hM => le_iInf fun C => ?_)
        refine EReal.div_nonneg (add_nonneg (add_nonneg (EReal.coe_nonneg.mpr (Real.log_nonneg (Nat.one_le_cast.mpr hM))) ?_) ?_)
          (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
        · obtain ⟨ρ₀, hρ₀⟩ := (H N).hA_ne
          refine le_trans ?_ (le_iSup₂ (f := fun ρ (_ : ρ ∈ (H N).A) => _) ρ₀ hρ₀)
          refine le_iInf₂ fun τ hτ => dMax_nonneg ?_ ((H N).hA_sub hρ₀)
          have hconv_D : Convex ℝ (DensitySet (d ^ (N + 1))) := by
            intro A hA B hB a b ha hb hab
            refine ⟨(posSemidef_smul_real hA.1 ha).add (posSemidef_smul_real hB.1 hb), ?_⟩
            have hsmul : ∀ (c : ℝ) (M : Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ), c • M = ((c : ℝ) : ℂ) • M := fun _ _ => rfl
            rw [Matrix.trace_add, hsmul a A, hsmul b B, Matrix.trace_smul, Matrix.trace_smul,
              hA.2, hB.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
          refine convexHull_min ?_ hconv_D hτ
          rintro _ ⟨_, ⟨j, rfl⟩, ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩⟩
          refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun i => (C.hblk_sub j (hτ_seq i)).1) (C.hrem_sub j hτ_rem).1), ?_⟩
          rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j hτ_rem).2, mul_one]
          have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
              (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
            intro k; induction k with
            | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
            | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
          exact htr_list _ τ_seq fun i => (C.hblk_sub j (hτ_seq i)).2
        · let j₀ : Fin M := ⟨0, hM⟩; obtain ⟨τ₀, hτ₀⟩ := C.hblk_ne j₀; obtain ⟨τr, hτr⟩ := C.hrem_ne j₀
          set τ_p := reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
            (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => τ₀)) τr)
          have hτ_p_mem : τ_p ∈ blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) ((N + 1) % (n₀ + 1))
              (div_mul_add_mod_eq (N + 1) (n₀ + 1)) (C.K_blk j₀) (C.K_rem j₀) :=
            ⟨fun _ => τ₀, τr, fun _ => hτ₀, hτr, rfl⟩
          refine le_trans ?_ (le_iSup (f := fun j => _) j₀)
          refine le_trans ?_ (le_iSup₂ (f := fun τ (_ : τ ∈ _) => _) τ_p hτ_p_mem)
          refine le_iInf₂ fun ρ' hρ' => dMax_nonneg ((H N).hA_sub hρ') ?_
          refine ⟨reindexMat_posSemidef _ (kronMat_posSemidef (kronListMat_posSemidef _ _ fun _ => (C.hblk_sub j₀ hτ₀).1) (C.hrem_sub j₀ hτr).1), ?_⟩
          rw [reindexMat_trace, kronMat_trace, (C.hrem_sub j₀ hτr).2, mul_one]
          have htr_list : ∀ (k : ℕ) (f : Fin k → Matrix (Fin (d ^ (n₀ + 1))) (Fin (d ^ (n₀ + 1))) ℂ),
              (∀ i, (f i).trace = 1) → (kronListMat k f).trace = 1 := by
            intro k; induction k with
            | zero => intro _ _; simp only [kronListMat, Matrix.trace_one, Fintype.card_fin, pow_zero, Nat.cast_one]
            | succ k ih => intro f hf; simp only [kronListMat, reindexMat_trace, kronMat_trace, hf 0, one_mul]; exact ih (fun i => f i.succ) (fun i => hf i.succ)
          exact htr_list _ _ fun _ => (C.hblk_sub j₀ hτ₀).2
      rw [hD] at hge0; exact not_lt.mpr hge0 (EReal.bot_lt_coe 0)
  | coe D_val =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      -- Frequently `limsup_N finiteCovDefect A n₀ N < D_val + δ / 2`, and eventually `log(4 v_n)/(n₀+1) < δ / 2`!
      have hfreq : ∃ᶠ n₀ in Filter.atTop,
          Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop < ((D_val + δ / 2 : ℝ) : EReal) :=
        Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) (by
          change deltaCov (fun N => (H N).A) < _; rw [hD]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have hev : ∀ᶠ n₀ in Filter.atTop,
          Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) < δ / 2 :=
        (tendsto_order.mp hlogv_tend).2 (δ / 2) (half_pos hδ)
      obtain ⟨n₀, h1, h2⟩ := (hfreq.and_eventually hev).exists
      have h3 := hno_eps n₀
      have h4 : (upperExp s r : EReal) ≤ ((L_H + D_val + δ : ℝ) : EReal) := by
        calc (upperExp s r : EReal)
            ≤ (L_H : EReal) + Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop +
                ((Real.log (4 * (v_n (n₀ + 1) c₀ : ℝ)) / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := h3
          _ ≤ (L_H : EReal) + ((D_val + δ / 2 : ℝ) : EReal) + ((δ / 2 : ℝ) : EReal) :=
              add_le_add (add_le_add le_rfl h1.le) (EReal.coe_le_coe_iff.mpr h2.le)
          _ = ((L_H + D_val + δ : ℝ) : EReal) := by
              rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
      exact EReal.coe_le_coe_iff.mp h4

/-- **Theorem 4, Part 1 (`thm:covering`, Eq. (`eq:dcov-lim`)):**
Whenever `d_α = lim_{N → ∞} d_{α, N}` exists for all `α > 1`, `H_N^{sand}(r) → H(r)` and
`H(r) ≤ lowerExp s r ≤ upperExp s r ≤ H(r) + Δ_cov(A)` for all `r ∈ ℝ`.
In particular, if `Δ_cov(A) = 0`, then `lowerExp s r = upperExp s r = H(r)` for all `r ∈ ℝ`! -/
theorem theorem4_part1_limit {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (r : ℝ) :
    Filter.Tendsto (fun N => finiteSandHoeffding (H N) r) Filter.atTop (nhds (hoeffdingAntiDiv d_fn r)) ∧
    hoeffdingAntiDiv d_fn r ≤ lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r ∧
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r ≤
      upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r ∧
    (upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r : EReal) ≤
      (hoeffdingAntiDiv d_fn r : EReal) + deltaCov (fun N => (H N).A) := by
  -- From `theorem1_part3_two_stage_gaps`, `H(r) ≤ lowerExp ≤ upperExp`!
  have hgaps := theorem1_part3_two_stage_gaps H hd r
  -- Uniform convergence of `t * dAlphaN (H N) (1/(1-t))` to `t * d_fn (1/(1-t))` on `(0, 1)` gives `H_N^{sand}(r) → H(r)`!
  -- Wait: we ALREADY proved uniform convergence of `phiN (H N)` in `Theorem1Parts234.lean`!
  have htend_H : Filter.Tendsto (fun N => finiteSandHoeffding (H N) r) Filter.atTop (nhds (hoeffdingAntiDiv d_fn r)) := by
    -- Show `|H_N^{sand}(r) - H(r)| ≤ sup_{t ∈ (0, 1)} |t * dAlphaN (H N) (1/(1-t)) - t * d_fn (1/(1-t))| → 0`!
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hc₀ : 0 ≤ c₀ := (H 0).hc₀
    -- Uniform `c₀`-Lipschitzness of `phiN (H N)` + pinching `|t dAlphaN - phiN| ≤ log(4 v_N)/(N+1)`!
    -- Pick finite grid `t_k = k / M` on `(0, 1)` with `c₀ / M < ε / 6`!
    set M : ℕ := Nat.ceil (6 * (c₀ + 1) / ε) + 2
    have hM_pos : 0 < M := by positivity
    -- Pointwise convergence at interior grid points `k = 1, ..., M - 1`!
    have hgrid_ev : ∀ᶠ N in Filter.atTop, ∀ k : Fin (M - 1),
        let t := ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
        |t * dAlphaN (H N) (1 / (1 - t)) - t * d_fn (1 / (1 - t))| < ε / 3 := by
      rw [Filter.eventually_all]
      intro k
      set t : ℝ := ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
      have ht0 : 0 < t := div_pos (by positivity) (Nat.cast_pos.mpr hM_pos)
      have ht1 : t < 1 := (div_lt_one (Nat.cast_pos.mpr hM_pos)).mpr (by exact_mod_cast (by omega : k.val + 1 < M))
      have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith) (by linarith)
      have htend := (tendsto_const_nhds (x := t)).mul (hd (1 / (1 - t)) hα)
      exact (Metric.tendsto_nhds.mp htend) (ε / 3) (by linarith)
    have hpinch_ev : ∀ᶠ N in Filter.atTop, Real.log (4 * (v_n (N + 1) c₀ : ℝ)) / ((N + 1 : ℕ) : ℝ) < ε / 6 := by
      have hlogv := tendsto_log_v_n_div c₀ hc₀
      exact (tendsto_order.mp hlogv).2 (ε / 6) (by linarith)
    filter_upwards [hgrid_ev, hpinch_ev] with N hgrid hpinch
    -- By uniform `c₀`-Lipschitzness of `phiN`, `|t * dAlphaN (H N) (1/(1-t)) - t * d_fn (1/(1-t))| < ε` for ALL `t ∈ (0, 1)`!
    have hunif : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        |t * dAlphaN (H N) (1 / (1 - t)) - t * d_fn (1 / (1 - t))| ≤ 5 * ε / 6 := by
      intro t ht
      -- Snap `t` to nearest interior grid point `t_k = (k + 1) / M` (`|t - t_k| ≤ 1 / M`)!
      let k_nat : ℕ := min (M - 2) (Nat.floor (t * (M : ℝ)))
      let k : Fin (M - 1) := ⟨k_nat, by omega⟩
      set tk : ℝ := ((k.val + 1 : ℕ) : ℝ) / (M : ℝ)
      have htk0 : 0 < tk := div_pos (by positivity) (Nat.cast_pos.mpr hM_pos)
      have htk1 : tk < 1 := (div_lt_one (Nat.cast_pos.mpr hM_pos)).mpr (by exact_mod_cast (by omega : k.val + 1 < M))
      have hdiff_t : |t - tk| ≤ 1 / (M : ℝ) := by
        have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
        have hfl_le : (Nat.floor (t * (M : ℝ)) : ℝ) ≤ t * (M : ℝ) := Nat.floor_le (mul_nonneg ht.1.le (Nat.cast_nonneg M))
        have hfl_lt : t * (M : ℝ) < (Nat.floor (t * (M : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_le]
        by_cases hc : Nat.floor (t * (M : ℝ)) ≤ M - 2
        · have hk_eq : (k.val : ℝ) = (Nat.floor (t * (M : ℝ)) : ℝ) := by simp only [k, k_nat, min_eq_right hc]
          simp only [tk, hk_eq]
          constructor
          · refine le_of_mul_le_mul_right ?_ hM_pos'
            rw [sub_mul, div_mul_cancel₀ _ hM_pos'.ne', neg_mul, one_div_mul_cancel hM_pos'.ne']; push_cast; linarith
          · refine le_of_mul_le_mul_right ?_ hM_pos'
            rw [sub_mul, div_mul_cancel₀ _ hM_pos'.ne', one_div_mul_cancel hM_pos'.ne']; push_cast; linarith
        · push Not at hc
          have hk_eq : k.val + 1 = M - 1 := by simp only [k, k_nat, min_eq_left hc.le]; omega
          have hfl_ge : ((M - 1 : ℕ) : ℝ) ≤ t * (M : ℝ) := by
            have : (M - 1 : ℕ) ≤ Nat.floor (t * (M : ℝ)) := by omega
            exact le_trans (Nat.cast_le.mpr this) hfl_le
          simp only [tk, hk_eq]
          constructor
          · refine le_of_mul_le_mul_right ?_ hM_pos'
            rw [sub_mul, div_mul_cancel₀ _ hM_pos'.ne', neg_mul, one_div_mul_cancel hM_pos'.ne']; linarith
          · refine le_of_mul_le_mul_right ?_ hM_pos'
            rw [sub_mul, div_mul_cancel₀ _ hM_pos'.ne', one_div_mul_cancel hM_pos'.ne']
            have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ M)
            nlinarith [ht.2]
      have hcM : c₀ * |t - tk| ≤ ε / 6 := by
        have hM_ge : 6 * (c₀ + 1) / ε ≤ (M : ℝ) := by
          simp only [M]; push_cast; linarith [Nat.le_ceil (6 * (c₀ + 1) / ε)]
        have h1 : c₀ * (1 / (M : ℝ)) ≤ ε / 6 := by
          rw [mul_one_div, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
          have h2 := (div_le_iff₀ hε).mp hM_ge; nlinarith
        exact le_trans (mul_le_mul_of_nonneg_left hdiff_t hc₀) h1
      -- `phiN (H N)` is `c₀`-Lipschitz on `(0, 1)`, and `t ↦ t * d_fn(1/(1-t))` is `c₀`-Lipschitz on `(0, 1)`!
      have hlip_of : ∀ n : ℕ, |phiN (H n) t - phiN (H n) tk| ≤ c₀ * |t - tk| := fun n => by
        rcases lt_trichotomy t tk with hlt | heq | hgt
        · have h := (theorem1_part2_sand_meas_lip (H n)).2 t ht tk ⟨htk0, htk1⟩ hlt
          rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ phiN (H n) tk - phiN (H n) t),
            abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ tk - t)]
          exact h.2
        · rw [heq]; simp
        · have h := (theorem1_part2_sand_meas_lip (H n)).2 tk ⟨htk0, htk1⟩ t ht hgt
          rw [abs_of_nonneg (by linarith : 0 ≤ phiN (H n) t - phiN (H n) tk),
            abs_of_nonneg (by linarith : 0 ≤ t - tk)]
          exact h.2
      have hlip_N := hlip_of N
      have hp_t := (theorem1_part2_sand_meas_lip (H N)).1 t ht
      have hp_tk := (theorem1_part2_sand_meas_lip (H N)).1 tk ⟨htk0, htk1⟩
      have hlip_lim : |t * d_fn (1 / (1 - t)) - tk * d_fn (1 / (1 - tk))| ≤ c₀ * |t - tk| := by
        have hdiff_lim : Filter.Tendsto (fun n => |phiN (H n) t - phiN (H n) tk|) Filter.atTop
            (nhds |t * d_fn (1 / (1 - t)) - tk * d_fn (1 / (1 - tk))|) := by
          have hphi_tend : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
              Filter.Tendsto (fun n => phiN (H n) u) Filter.atTop (nhds (u * d_fn (1 / (1 - u)))) := fun u hu => by
            have hαu : 1 < 1 / (1 - u) := one_lt_one_div (by linarith [hu.2]) (by linarith [hu.1])
            have hlim := (tendsto_const_nhds (x := u)).mul (hd _ hαu)
            have hlo : Filter.Tendsto (fun n => u * dAlphaN (H n) (1 / (1 - u)) -
                Real.log (4 * (v_n (n + 1) c₀ : ℝ)) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds (u * d_fn (1 / (1 - u)))) := by
              simpa using hlim.sub (tendsto_log_v_n_div c₀ hc₀)
            exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlim
              (Eventually.of_forall fun n => by linarith [(theorem1_part2_sand_meas_lip (H n)).1 u hu])
              (Eventually.of_forall fun n => ((theorem1_part2_sand_meas_lip (H n)).1 u hu).1)
          exact ((hphi_tend t ht).sub (hphi_tend tk ⟨htk0, htk1⟩)).abs
        exact le_of_tendsto hdiff_lim (Eventually.of_forall hlip_of)
      have hgk := hgrid k
      dsimp only at hgk
      -- Triangle inequality!
      have h1 := (abs_le.mp hlip_N).1; have h2 := (abs_le.mp hlip_N).2
      have h3 := (abs_le.mp hlip_lim).1; have h4 := (abs_le.mp hlip_lim).2
      have h5 := (abs_lt.mp hgk).1; have h6 := (abs_lt.mp hgk).2
      exact abs_le.mpr ⟨by linarith [hp_t.1, hp_t.2, hp_tk.1, hp_tk.2],
        by linarith [hp_t.1, hp_t.2, hp_tk.1, hp_tk.2]⟩
    -- Hence `|H_N^{sand}(r) - H(r)| ≤ 5 ε / 6 < ε`!
    have hbdd_lim : BddAbove ((fun t : ℝ => t * r - t * d_fn (1 / (1 - t))) '' Set.Ioo (0 : ℝ) 1) := by
      refine ⟨max r 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
      have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
      have hd_nn : 0 ≤ d_fn (1 / (1 - t)) := ge_of_tendsto (hd _ hα) (Eventually.of_forall fun k => by
        obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H k) hα
        have hQc : 1 ≤ (⨅ ρ' ∈ (H k).A, ⨅ σ' ∈ (H k).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
          rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
            (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
            (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
          exact hQ1
        exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (Real.log_nonneg hQc))
      nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
    have hbdd_N : BddAbove ((fun t : ℝ => t * r - t * dAlphaN (H N) (1 / (1 - t))) '' Set.Ioo (0 : ℝ) 1) := by
      refine ⟨max r 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
      have hα : 1 < 1 / (1 - t) := one_lt_one_div (by linarith [ht.2]) (by linarith [ht.1])
      obtain ⟨hQ1, hQe⟩ := sandwichedRenyiExp_inf_bounds (H N) hα
      have hQc : 1 ≤ (⨅ ρ' ∈ (H N).A, ⨅ σ' ∈ (H N).B, sandwichedRenyiExp (1 / (1 - t)) ρ' σ').toReal := by
        rw [← EReal.coe_le_coe_iff, EReal.coe_toReal
          (ne_of_lt (lt_of_le_of_lt hQe (EReal.coe_lt_top _)))
          (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 1) hQ1))]
        exact hQ1
      have hd_nn : 0 ≤ dAlphaN (H N) (1 / (1 - t)) :=
        mul_nonneg (one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (Real.log_nonneg hQc)
      nlinarith [ht.1, ht.2, le_max_left r 0, le_max_right r 0]
    rw [Real.dist_eq, abs_lt]
    have hle1 : finiteSandHoeffding (H N) r ≤ hoeffdingAntiDiv d_fn r + 5 * ε / 6 := by
      unfold finiteSandHoeffding hoeffdingAntiDiv
      refine csSup_le ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := le_csSup hbdd_lim ⟨t, ht, rfl⟩
      linarith [(abs_le.mp (hunif t ht)).1]
    have hle2 : hoeffdingAntiDiv d_fn r ≤ finiteSandHoeffding (H N) r + 5 * ε / 6 := by
      unfold finiteSandHoeffding hoeffdingAntiDiv
      refine csSup_le ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have h1 := le_csSup hbdd_N ⟨t, ht, rfl⟩
      linarith [(abs_le.mp (hunif t ht)).2]
    exact ⟨by linarith, by linarith⟩
  have hcov := theorem4_part1_covering_bound H hB_primal hB_polar r
  rw [htend_H.limsup_eq] at hcov
  exact ⟨htend_H, le_trans hgaps.1 hgaps.2.1, hgaps.2.2, hcov⟩

/-! ### 3. Theorem 4, Part 2: Unified Equality Corollaries (`Δ_cov(A) = 0`) -/

/-- Immediate corollary: whenever `d_α = lim_N d_{α, N}` exists and `Δ_cov(A) ≤ 0`
(equivalently `Δ_cov(A) = 0`), we have `lowerExp s r = upperExp s r = H(r)` for ALL `r ∈ ℝ`! -/
theorem theorem4_part2_of_deltaCov_zero {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (hcov0 : deltaCov (fun N => (H N).A) ≤ 0) (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  obtain ⟨_, h1, h2, h3⟩ := theorem4_part1_limit H hB_primal hB_polar d_fn hd r
  have hup_le : upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r ≤ hoeffdingAntiDiv d_fn r := by
    have h4 : (upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r : EReal) ≤ (hoeffdingAntiDiv d_fn r : EReal) :=
      calc _ ≤ (hoeffdingAntiDiv d_fn r : EReal) + deltaCov (fun N => (H N).A) := h3
        _ ≤ (hoeffdingAntiDiv d_fn r : EReal) + 0 := add_le_add le_rfl hcov0
        _ = (hoeffdingAntiDiv d_fn r : EReal) := add_zero _
    exact EReal.coe_le_coe_iff.mp h4
  exact ⟨le_antisymm (le_trans h2 hup_le) h1, le_antisymm hup_le (le_trans h1 h2)⟩

/-- **Theorem 4, Part 2(i):** Any tensor-stable null with `Δ_sep(A) ≤ 0` (including arbitrary
curved separable hulls `A_n = conv(A_1^{⊗ n})`) obeys `lowerExp s r = upperExp s r = H(r)`
for all `r ∈ ℝ`. -/
theorem theorem4_part2_i_deltaSep_zero {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hA_ts : ∀ m n : ℕ, ∀ ρ₁ ∈ (H m).A, ∀ ρ₂ ∈ (H n).A,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ρ₁ ρ₂) ∈ (H (m + n + 1)).A)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (hsep0 : deltaSep (fun N => (H N).A) (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) ≤ 0) (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r :=
  theorem4_part2_of_deltaCov_zero H hB_primal hB_polar d_fn hd
    (le_trans (deltaCov_le_deltaSep _ (fun N => (H N).hA_ne) (fun N => (H N).hA_sub)
      (fun N => (H N).hA_conv) (fun N => (H N).hA_comp) hA_ts) hsep0) r

/-- **Theorem 4, Part 2(ii)–(iii) unified:** Any sequence of nulls `A_N` admitting for each
sufficiently large block size `n₀` (or along a cofinal sequence of block sizes) a sequence of
block coverings `C_{n₀, N}` of size `M_N` with `N⁻¹ log M_N → 0` and uniform per-cut slack
`lFwd ≤ m * C_cut`, `lBwd ≤ m * C_cut` has `Δ_cov(A) ≤ 0`, hence all-rate equality
`lowerExp s r = upperExp s r = H(r)` whenever `d_α = lim_N d_{α, N}` exists! -/
theorem theorem4_part2_subexp_cover {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (C_cut : ℝ) (hC_cut : 0 ≤ C_cut)
    (hcov_ex : ∃ᶠ n₀ in Filter.atTop, ∃ (M : ℕ → ℕ), (∀ N, 0 < M N) ∧
      Filter.Tendsto (fun N : ℕ => Real.log ((M N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ N, ∃ C : BlockCover d (n₀ + 1) (N + 1) (M N),
        lFwd (H N).A C ≤ ((((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut) : ℝ) : EReal) ∧
        lBwd (H N).A C ≤ ((((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut) : ℝ) : EReal)) (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  refine theorem4_part2_of_deltaCov_zero H hB_primal hB_polar d_fn hd ?_ r
  -- Show `limsup_N finiteCovDefect A n₀ N ≤ 2 * C_cut / (n₀ + 1)` along a cofinal sequence of `n₀`,
  -- so `deltaCov A ≤ liminf ≤ 0`!
  have hbound_n0 : ∃ᶠ n₀ in Filter.atTop,
      Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop ≤
        ((2 * C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
    refine hcov_ex.mono fun n₀ ⟨M, hM_pos, hM_tend, hC_ex⟩ => ?_
    have hpt : ∀ N : ℕ, finiteCovDefect (fun k => (H k).A) n₀ N ≤
        ((Real.log ((M N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) + 2 * C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal) := by
      intro N
      obtain ⟨C, hfwd, hbwd⟩ := hC_ex N
      refine le_trans (iInf₂_le (M N) (hM_pos N)) (le_trans (iInf_le _ C) ?_)
      have hnum : (Real.log ((M N : ℕ) : ℝ) : EReal) + lFwd (H N).A C + lBwd (H N).A C ≤
          ((Real.log ((M N : ℕ) : ℝ) + 2 * (((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut : ℝ) : EReal) := by
        calc _ ≤ (Real.log ((M N : ℕ) : ℝ) : EReal) + ((((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut) : ℝ) : EReal) +
              ((((((N + 1) / (n₀ + 1) : ℕ) : ℝ) * C_cut) : ℝ) : EReal) :=
              add_le_add (add_le_add le_rfl hfwd) hbwd
          _ = _ := by rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
      have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (N + 1))) hnum
      refine le_trans hdiv ?_
      rw [← EReal.coe_div, EReal.coe_le_coe_iff, add_div]
      refine add_le_add le_rfl ?_
      have hm_le : (((N + 1) / (n₀ + 1) : ℕ) : ℝ) * ((n₀ + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (N + 1) (n₀ + 1)
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hn_pos : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n₀)
      rw [div_le_div_iff₀ hN_pos hn_pos]; nlinarith
    have htend_rhs : Filter.Tendsto (fun N : ℕ =>
        ((Real.log ((M N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) + 2 * C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop (nhds ((2 * C_cut / ((n₀ + 1 : ℕ) : ℝ) : ℝ) : EReal)) := by
      have h1 : Filter.Tendsto (fun N : ℕ => Real.log ((M N : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) + 2 * C_cut / ((n₀ + 1 : ℕ) : ℝ))
          Filter.atTop (nhds (2 * C_cut / ((n₀ + 1 : ℕ) : ℝ))) := by
        simpa using hM_tend.add tendsto_const_nhds
      exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp h1
    exact le_trans (Filter.limsup_le_limsup (Eventually.of_forall hpt)) (le_of_eq htend_rhs.limsup_eq)
  have htend0 : Filter.Tendsto (fun n₀ : ℕ => 2 * C_cut / ((n₀ + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := 2 * C_cut)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle_eps : ∀ ε : ℝ, 0 < ε → deltaCov (fun k => (H k).A) ≤ (ε : EReal) := fun ε hε => by
    have hev : ∀ᶠ n₀ in Filter.atTop, 2 * C_cut / ((n₀ + 1 : ℕ) : ℝ) < ε :=
      htend0.eventually (gt_mem_nhds hε)
    have hfreq : ∃ᶠ n₀ in Filter.atTop,
        Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop ≤ (ε : EReal) :=
      (hbound_n0.and_eventually hev).mono fun _ ⟨h1, h2⟩ => le_trans h1 (EReal.coe_le_coe_iff.mpr h2.le)
    exact Filter.liminf_le_of_frequently_le' hfreq
  cases hval : deltaCov (fun k => (H k).A) with
  | bot => exact bot_le
  | top =>
      have h1 := hle_eps 1 one_pos
      rw [hval] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top 1))
  | coe x =>
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := hle_eps ε hε
      rw [hval, EReal.coe_le_coe_iff] at h1
      linarith

/-- **Theorem 4, Part 2(iv):** Compound faithful i.i.d. nulls `A_N = conv{ρ^{⊗ (N+1)} : ρ ∈ S₀}`
for any compact subset `S₀ ⊆ {ρ ∈ DensitySet d | ρ.PosDef}` have `Δ_cov(A) ≤ 0`, hence
`lowerExp s r = upperExp s r = H(r)` for all `r ∈ ℝ`! -/
theorem theorem4_part2_iv_compound_faithful {d : ℕ} {c₀ : ℝ}
    (H : (N : ℕ) → BlockHypothesis (d ^ (N + 1)) (N + 1) c₀)
    (hB_primal : ∀ m n : ℕ, ∀ σ₁ ∈ (H m).B, ∀ σ₂ ∈ (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat σ₁ σ₂) ∈ (H (m + n + 1)).B)
    (hB_polar : ∀ m n : ℕ, ∀ ω₁ ∈ posPolar (H m).B, ∀ ω₂ ∈ posPolar (H n).B,
      reindexMat (finPowAddSuccEquiv d m n) (kronMat ω₁ ω₂) ∈ posPolar (H (m + n + 1)).B)
    (S₀ : Set (Matrix (Fin d) (Fin d) ℂ)) (hS₀_ne : S₀.Nonempty) (hS₀_comp : IsCompact S₀)
    (hS₀_sub : S₀ ⊆ DensitySet d) (hS₀_pd : ∀ ρ ∈ S₀, ρ.PosDef)
    (hA_eq : ∀ N : ℕ, (H N).A = convexHull ℝ { matPow ρ (N + 1) | ρ ∈ S₀ })
    (d_fn : ℝ → ℝ) (hd : ∀ α > 1, Filter.Tendsto (fun N => dAlphaN (H N) α) Filter.atTop (nhds (d_fn α)))
    (r : ℝ) :
    lowerExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r ∧
    upperExp (fun N => finiteExp (H N).A (H N).B (N + 1)) r = hoeffdingAntiDiv d_fn r := by
  refine theorem4_part2_of_deltaCov_zero H hB_primal hB_polar d_fn hd ?_ r
  -- Compactness of `S₀` + `ρ.PosDef` gives `γ > 0` such that `γ • 1 ≤ ρ` for all `ρ ∈ S₀`!
  -- Wait: for every `ρ ∈ S₀`, `λ_min(ρ) > 0`, and `ρ ↦ inf_{‖x‖=1} ⟨x, ρ x⟩` is continuous on `S₀`,
  -- OR even simpler: for each `ρ ∈ S₀`, `∃ γ_ρ > 0, (γ_ρ • 1) ≤ ρ`, and the open set
  -- `U_ρ := {σ | ‖σ - ρ‖_F < γ_ρ / 2}` satisfies `(γ_ρ / 2) • 1 ≤ σ`! By compactness of `S₀`,
  -- a finite subcover gives a uniform `γ > 0`!
  have hγ_ex : ∃ γ : ℝ, 0 < γ ∧ ∀ ρ ∈ S₀, ((γ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ ρ := by
    have hloc : ∀ ρ ∈ S₀, ∃ γ_ρ : ℝ, 0 < γ_ρ ∧ ((γ_ρ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) ≤ ρ := by
      intro ρ hρ
      have hpd := hS₀_pd ρ hρ
      have hd_pos : 0 < d := by
        by_contra h0; have hd0 : d = 0 := by omega
        have htr := (hS₀_sub hρ).2; subst hd0; simp [Matrix.trace] at htr
      let m_eig : ℝ := Finset.univ.inf' ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩ (fun i => hpd.isHermitian.eigenvalues i)
      have hmin_pos : 0 < m_eig :=
        (Finset.lt_inf'_iff _).mpr fun i _ => hpd.eigenvalues_pos i
      refine ⟨m_eig, hmin_pos, ?_⟩
      rw [Matrix.le_iff]
      set U : Matrix (Fin d) (Fin d) ℂ := ↑hpd.isHermitian.eigenvectorUnitary
      have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
      have hdiag : (Matrix.diagonal (fun i : Fin d => ((hpd.isHermitian.eigenvalues i - m_eig : ℝ) : ℂ))).PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i
        rw [Complex.nonneg_iff]
        exact ⟨by simp; linarith [Finset.inf'_le (fun j => hpd.isHermitian.eigenvalues j) (Finset.mem_univ i)], by simp⟩
      have hconj := hdiag.mul_mul_conjTranspose_same U
      have heq : U * Matrix.diagonal (fun i : Fin d => ((hpd.isHermitian.eigenvalues i - m_eig : ℝ) : ℂ)) * Uᴴ =
          ρ - ((m_eig : ℝ) : ℂ) • 1 := by
        have hsp : ρ = U * Matrix.diagonal (fun i => ((hpd.isHermitian.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose, Function.comp_def] using hpd.isHermitian.spectral_theorem
        have h1 : ((m_eig : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
            U * Matrix.diagonal (fun _ : Fin d => ((m_eig : ℝ) : ℂ)) * Uᴴ := by
          rw [show Matrix.diagonal (fun _ : Fin d => ((m_eig : ℝ) : ℂ)) = ((m_eig : ℝ) : ℂ) • 1 by
              ext i j; by_cases h : i = j <;> simp [h],
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
        conv_rhs => rw [hsp, h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
      rwa [heq] at hconj
    choose γ_of hγ_pos hγ_le using fun p : S₀ => hloc p.1 p.2
    let U_open : S₀ → Set (Matrix (Fin d) (Fin d) ℂ) := fun p =>
      { σ | Real.sqrt (frobNormSq (σ - p.1)) < γ_of p / 2 }
    have hU_open : ∀ p : S₀, IsOpen (U_open p) := fun p =>
      isOpen_lt (Real.continuous_sqrt.comp (by unfold frobNormSq; fun_prop)) continuous_const
    have hU_cov : S₀ ⊆ ⋃ p : S₀, U_open p := fun ρ hρ =>
      Set.mem_iUnion.mpr ⟨⟨ρ, hρ⟩, by simp [U_open, frobNormSq, hγ_pos ⟨ρ, hρ⟩]⟩
    obtain ⟨t_fin, ht_cov⟩ := hS₀_comp.elim_finite_subcover U_open hU_open hU_cov
    have ht_ne : t_fin.Nonempty := by
      obtain ⟨ρ₀, hρ₀⟩ := hS₀_ne
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov hρ₀)
      exact ⟨p, hp⟩
    refine ⟨t_fin.inf' ht_ne (fun p => γ_of p / 2), (Finset.lt_inf'_iff _).mpr fun p _ => half_pos (hγ_pos p), fun ρ hρ => ?_⟩
    obtain ⟨p, hp, hρU⟩ := Set.mem_iUnion₂.mp (ht_cov hρ)
    have hinf_le : t_fin.inf' ht_ne (fun q => γ_of q / 2) ≤ γ_of p / 2 := Finset.inf'_le _ hp
    have h1 := hermitian_le_sqrt_frobNormSq ((hS₀_sub p.2).1.isHermitian.sub (hS₀_sub hρ).1.isHermitian)
    have hfrob_sym : Real.sqrt (frobNormSq (p.1 - ρ)) < γ_of p / 2 := by
      have : frobNormSq (p.1 - ρ) = frobNormSq (ρ - p.1) := by
        simp only [frobNormSq, Matrix.sub_apply]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]
      rw [this]; exact hρU
    rw [Matrix.le_iff]
    have hsplit : ρ - ((t_fin.inf' ht_ne (fun q => γ_of q / 2) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        (((γ_of p / 2 - t_fin.inf' ht_ne (fun q => γ_of q / 2) : ℝ) : ℂ) • 1) +
        (p.1 - ((γ_of p : ℝ) : ℂ) • 1) +
        (((γ_of p / 2 - Real.sqrt (frobNormSq (p.1 - ρ)) : ℝ) : ℂ) • 1) +
        (((Real.sqrt (frobNormSq (p.1 - ρ)) : ℝ) : ℂ) • 1 - (p.1 - ρ)) := by
      ext i j; simp; ring
    rw [hsplit]
    exact (((posSemidef_smul_real Matrix.PosSemidef.one (by linarith)).add (Matrix.le_iff.mp (hγ_le p))).add
      (posSemidef_smul_real Matrix.PosSemidef.one (by linarith))).add (Matrix.le_iff.mp h1)
  obtain ⟨γ, hγ_pos, hγ_le⟩ := hγ_ex
  -- For any `δ > 0`, a finite Frobenius `δ`-net `{ρ_1, ..., ρ_M}` of `S₀` gives `lBwd = 0` and
  -- `lFwd ≤ (N + 1) * log(1 + δ / γ)` at EVERY `(n₀, N)`, so `deltaCov A ≤ log(1 + δ / γ) → 0`!
  have hfor_δ : ∀ δ > 0, deltaCov (fun N => (H N).A) ≤ ((Real.log (1 + δ / γ) : ℝ) : EReal) := by
    intro δ hδ
    let B_open : S₀ → Set (Matrix (Fin d) (Fin d) ℂ) := fun p => { σ | Real.sqrt (frobNormSq (p.1 - σ)) < δ }
    have hB_open : ∀ p : S₀, IsOpen (B_open p) := fun p =>
      isOpen_lt (Real.continuous_sqrt.comp (by unfold frobNormSq; fun_prop)) continuous_const
    have hB_cov : S₀ ⊆ ⋃ p : S₀, B_open p := fun ρ hρ =>
      Set.mem_iUnion.mpr ⟨⟨ρ, hρ⟩, by simp [B_open, frobNormSq, hδ]⟩
    obtain ⟨t_fin, ht_cov⟩ := hS₀_comp.elim_finite_subcover B_open hB_open hB_cov
    have ht_ne : t_fin.Nonempty := by
      obtain ⟨ρ₀, hρ₀⟩ := hS₀_ne
      obtain ⟨p, hp, _⟩ := Set.mem_iUnion₂.mp (ht_cov hρ₀)
      exact ⟨p, hp⟩
    set M : ℕ := t_fin.card
    have hM_pos : 0 < M := ht_ne.card_pos
    let e_net : Fin M ≃ t_fin := (Fintype.equivFinOfCardEq (by simp [M])).symm
    let ρ_net : Fin M → Matrix (Fin d) (Fin d) ℂ := fun j => (e_net j).1.1
    have hρ_net_mem : ∀ j, ρ_net j ∈ S₀ := fun j => (e_net j).1.2
    -- Every `ρ ∈ S₀` has some `j : Fin M` with `ρ_net j ≤ (1 + δ / γ) • ρ`!
    have hnet_dom : ∀ ρ ∈ S₀, ∃ j : Fin M, ρ_net j ≤ ((1 + δ / γ : ℝ) : ℂ) • ρ := by
      intro ρ hρ
      obtain ⟨p, hp, hρB⟩ := Set.mem_iUnion₂.mp (ht_cov hρ)
      refine ⟨e_net.symm ⟨p, hp⟩, ?_⟩
      have heq : ρ_net (e_net.symm ⟨p, hp⟩) = p.1 := by simp [ρ_net]
      rw [heq, Matrix.le_iff]
      have h1 := hermitian_le_sqrt_frobNormSq ((hS₀_sub p.2).1.isHermitian.sub (hS₀_sub hρ).1.isHermitian)
      have hsplit : ((1 + δ / γ : ℝ) : ℂ) • ρ - p.1 =
          (((δ / γ : ℝ) : ℂ) • (ρ - ((γ : ℝ) : ℂ) • 1)) +
          (((δ - Real.sqrt (frobNormSq (p.1 - ρ)) : ℝ) : ℂ) • 1) +
          (((Real.sqrt (frobNormSq (p.1 - ρ)) : ℝ) : ℂ) • 1 - (p.1 - ρ)) := by
        ext i k; simp; field_simp [hγ_pos.ne']; ring
      rw [hsplit]
      exact ((posSemidef_smul_real (Matrix.le_iff.mp (hγ_le ρ hρ)) (by positivity)).add
        (posSemidef_smul_real Matrix.PosSemidef.one (by linarith [show Real.sqrt (frobNormSq (p.1 - ρ)) < δ from hρB]))).add
        (Matrix.le_iff.mp h1)
    -- At every `(n₀, N)`, form singleton covering `K_blk j = {matPow (ρ_net j) (n₀ + 1)}`, `K_rem j = {matPow (ρ_net j) r₀}`!
    have hdef_le : ∀ n₀ N : ℕ, finiteCovDefect (fun k => (H k).A) n₀ N ≤
        ((Real.log (M : ℝ) / ((N + 1 : ℕ) : ℝ) + Real.log (1 + δ / γ) : ℝ) : EReal) := by
      intro n₀ N
      set r₀ := (N + 1) % (n₀ + 1)
      let C_net : BlockCover d (n₀ + 1) (N + 1) M :=
        { K_blk := fun j => {matPow (ρ_net j) (n₀ + 1)}
          K_rem := fun j => {matPow (ρ_net j) r₀}
          hblk_ne := fun j => Set.singleton_nonempty _
          hblk_sub := fun j => Set.singleton_subset_iff.mpr (matPow_densitySet (hS₀_sub (hρ_net_mem j)) _)
          hblk_conv := fun j => convex_singleton _
          hblk_comp := fun j => isCompact_singleton
          hrem_ne := fun j => Set.singleton_nonempty _
          hrem_sub := fun j => Set.singleton_subset_iff.mpr (matPow_densitySet (hS₀_sub (hρ_net_mem j)) _)
          hrem_conv := fun j => convex_singleton _
          hrem_comp := fun j => isCompact_singleton }
      refine le_trans (iInf₂_le M hM_pos) (le_trans (iInf_le _ C_net) ?_)
      -- Note: for every `j`, the unique element of `blockProdSet ... j` is `matPow (ρ_net j) (N + 1) ∈ (H N).A`!
      have hprod_eq : ∀ j : Fin M, ∀ τ ∈ blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) r₀
          (div_mul_add_mod_eq (N + 1) (n₀ + 1)) (C_net.K_blk j) (C_net.K_rem j),
          τ = matPow (ρ_net j) (N + 1) := by
        rintro j τ ⟨τ_seq, τ_rem, hτ_seq, hτ_rem, rfl⟩
        have hseq : τ_seq = fun _ => matPow (ρ_net j) (n₀ + 1) := funext fun i => Set.mem_singleton_iff.mp (hτ_seq i)
        have hrem : τ_rem = matPow (ρ_net j) r₀ := Set.mem_singleton_iff.mp hτ_rem
        rw [hseq, hrem]
        -- Both sides are just `matPow (ρ_net j) (N + 1)` via `kronMat` associativity!
        have hlist_pow : ∀ k : ℕ, kronListMat k (fun _ : Fin k => matPow (ρ_net j) (n₀ + 1)) =
            reindexMat (finCongr (by rw [← pow_mul, mul_comm])) (matPow (ρ_net j) (k * (n₀ + 1))) := by
          intro k; induction k with
          | zero =>
              ext a b
              have ha : a = b := Fin.ext (by have := a.isLt; have := b.isLt; simp only [pow_zero] at *; omega)
              subst ha
              simp only [kronListMat, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply_eq]
              have h0 : 0 * (n₀ + 1) = 0 := zero_mul _
              have h1 : ∀ (m' : ℕ) (hm' : m' = 0) (u : Fin (d ^ m')), matPow (ρ_net j) m' u u = 1 := by
                rintro _ rfl u; simp [matPow]
              exact (h1 _ h0 _).symm
          | succ k ih =>
              simp only [kronListMat, ih]
              have hadd := reindex_kronMat_matPow (ρ_net j) (n₀ + 1) (k * (n₀ + 1))
              have hidx : n₀ + 1 + k * (n₀ + 1) = (k + 1) * (n₀ + 1) := by ring
              have hpow_eq : (d ^ (n₀ + 1)) ^ (k + 1) = d ^ (n₀ + 1 + k * (n₀ + 1)) := by
                rw [← pow_mul, mul_comm, ← hidx]
              have hpow_d : d ^ (k * (n₀ + 1)) = (d ^ (n₀ + 1)) ^ k := by rw [← pow_mul, mul_comm]
              ext a b
              have h1 := congrFun (congrFun hadd ⟨a.val, by rw [← hpow_eq]; exact a.isLt⟩)
                ⟨b.val, by rw [← hpow_eq]; exact b.isLt⟩
              simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
                Matrix.of_apply, finPowSuccEquiv, finPowAddEquiv, finCongr_symm,
                finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat] at h1 ⊢
              have hcast_mp : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (u v : Fin (d ^ m₁)),
                  matPow (ρ_net j) m₁ u v =
                  matPow (ρ_net j) m₂ ⟨u.val, by rw [← hm]; exact u.isLt⟩ ⟨v.val, by rw [← hm]; exact v.isLt⟩ := by
                rintro _ _ rfl u v; rfl
              rw [hcast_mp _ _ hidx] at h1
              have hgoal_rhs : matPow (ρ_net j) ((k + 1) * (n₀ + 1)) ((finCongr (by rw [← pow_mul, mul_comm])) a)
                  ((finCongr (by rw [← pow_mul, mul_comm])) b) =
                  matPow (ρ_net j) ((k + 1) * (n₀ + 1)) ⟨a.val, by rw [← hidx, ← hpow_eq]; exact a.isLt⟩
                  ⟨b.val, by rw [← hidx, ← hpow_eq]; exact b.isLt⟩ := by
                congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk]
              rw [hgoal_rhs, ← h1]
              congr 1
              · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow_d]
              · congr 1 <;> apply Fin.ext <;> simp [finCongr, Equiv.coe_fn_mk, hpow_d]
        rw [hlist_pow]
        have hadd := reindex_kronMat_matPow (ρ_net j) (((N + 1) / (n₀ + 1)) * (n₀ + 1)) r₀
        have hdiv := div_mul_add_mod_eq (N + 1) (n₀ + 1)
        ext a b
        have h1 := congrFun (congrFun hadd ⟨a.val, by rw [hdiv]; exact a.isLt⟩) ⟨b.val, by rw [hdiv]; exact b.isLt⟩
        simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat, Matrix.of_apply,
          finPowAddEquiv, finCongr_symm, finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat] at h1 ⊢
        have hcast_mp : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (u v : Fin (d ^ m₁)),
            matPow (ρ_net j) m₁ u v =
            matPow (ρ_net j) m₂ ⟨u.val, by rw [← hm]; exact u.isLt⟩ ⟨v.val, by rw [← hm]; exact v.isLt⟩ := by
          rintro _ _ rfl u v; rfl
        rw [hcast_mp _ _ hdiv] at h1
        rw [← h1]
        congr 1
      have hbwd0 : lBwd (H N).A C_net ≤ 0 := by
        refine iSup_le fun j => iSup₂_le fun τ hτ => ?_
        rw [hprod_eq j τ hτ]
        have hmem : matPow (ρ_net j) (N + 1) ∈ (H N).A := by
          rw [hA_eq N]; exact subset_convexHull ℝ _ ⟨ρ_net j, hρ_net_mem j, rfl⟩
        exact le_trans (iInf₂_le _ hmem) dMax_self
      have hfwd_le : lFwd (H N).A C_net ≤ (((((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : EReal) := by
        -- For every `ρ ∈ S₀`, `matPow (ρ_net j) (N + 1) ≤ (1 + δ/γ)^(N+1) • matPow ρ (N + 1)`!
        -- By convexity, every `σ ∈ convexHull {matPow ρ (N + 1) | ρ ∈ S₀}` is dominated by a convex combination of `matPow (ρ_net j) (N + 1)`!
        have hgen_le : ∀ σ ∈ { matPow ρ (N + 1) | ρ ∈ S₀ },
            ∃ τ ∈ convexHull ℝ (⋃ j : Fin M,
              blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) r₀ (div_mul_add_mod_eq (N + 1) (n₀ + 1))
                (C_net.K_blk j) (C_net.K_rem j)),
              τ ≤ ((Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : ℂ) • σ := by
          rintro _ ⟨ρ, hρ, rfl⟩
          obtain ⟨j, hj⟩ := hnet_dom ρ hρ
          refine ⟨matPow (ρ_net j) (N + 1), ?_, ?_⟩
          · refine subset_convexHull ℝ _ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
            have hmem_bp : reindexMat (finCongr (by rw [← pow_mul, mul_comm (n₀ + 1), ← pow_add, div_mul_add_mod_eq (N + 1) (n₀ + 1)]))
                (kronMat (kronListMat ((N + 1) / (n₀ + 1)) (fun _ => matPow (ρ_net j) (n₀ + 1))) (matPow (ρ_net j) r₀)) ∈
                blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) r₀ (div_mul_add_mod_eq (N + 1) (n₀ + 1))
                  (C_net.K_blk j) (C_net.K_rem j) :=
              ⟨fun _ => matPow (ρ_net j) (n₀ + 1), matPow (ρ_net j) r₀, fun _ => rfl, rfl, rfl⟩
            rwa [hprod_eq j _ hmem_bp] at hmem_bp
          · have hexp : Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) = (1 + δ / γ) ^ (N + 1) := by
              rw [mul_comm, ← Real.rpow_def_of_pos (by positivity : 0 < 1 + δ / γ), Real.rpow_natCast]
            rw [hexp]
            -- Induction on `k`: `A ≤ c • B ⇒ matPow A k ≤ c^k • matPow B k`!
            have hpow_mono : ∀ (k : ℕ), matPow (ρ_net j) k ≤ (((1 + δ / γ) ^ k : ℝ) : ℂ) • matPow ρ k := by
              intro k; induction k with
              | zero => simp only [matPow, pow_zero, Complex.ofReal_one, one_smul]; exact le_rfl
              | succ k ih =>
                  simp only [matPow, pow_succ]
                  have h1 : kronMat (matPow (ρ_net j) k) (ρ_net j) ≤
                      kronMat ((((1 + δ / γ) ^ k : ℝ) : ℂ) • matPow ρ k) (((1 + δ / γ : ℝ) : ℂ) • ρ) := by
                    rw [Matrix.le_iff]
                    have hdiff : kronMat ((((1 + δ / γ) ^ k : ℝ) : ℂ) • matPow ρ k) (((1 + δ / γ : ℝ) : ℂ) • ρ) -
                        kronMat (matPow (ρ_net j) k) (ρ_net j) =
                        kronMat ((((1 + δ / γ) ^ k : ℝ) : ℂ) • matPow ρ k - matPow (ρ_net j) k) (((1 + δ / γ : ℝ) : ℂ) • ρ) +
                        kronMat (matPow (ρ_net j) k) (((1 + δ / γ : ℝ) : ℂ) • ρ - ρ_net j) := by
                      ext a b; simp [kronMat]; ring
                    rw [hdiff]
                    exact (kronMat_posSemidef (Matrix.le_iff.mp ih) (posSemidef_smul_real (hS₀_sub hρ).1 (by positivity))).add
                      (kronMat_posSemidef (matPow_posSemidef (hS₀_sub (hρ_net_mem j)).1 k) (Matrix.le_iff.mp hj))
                  rw [kronMat_smul_left, kronMat_smul_right, smul_smul, ← Complex.ofReal_mul] at h1
                  rw [Matrix.le_iff] at h1 ⊢
                  have hre := reindexMat_posSemidef (finCongr (pow_succ d k).symm) h1
                  have hsub_re : reindexMat (finCongr (pow_succ d k).symm)
                      (((((1 + δ / γ) ^ k * (1 + δ / γ) : ℝ) : ℂ) • kronMat (matPow ρ k) ρ) -
                        kronMat (matPow (ρ_net j) k) (ρ_net j)) =
                      ((((1 + δ / γ) ^ k * (1 + δ / γ) : ℝ) : ℂ) •
                        reindexMat (finCongr (pow_succ d k).symm) (kronMat (matPow ρ k) ρ)) -
                      reindexMat (finCongr (pow_succ d k).symm) (kronMat (matPow (ρ_net j) k) (ρ_net j)) := by
                    ext a b; simp [reindexMat]
                  rwa [hsub_re] at hre
            exact hpow_mono (N + 1)
        -- Extend `hgen_le` to all `σ ∈ convexHull ℝ {matPow ρ (N + 1) | ρ ∈ S₀} = (H N).A`!
        let S_ok : Set (Matrix (Fin (d ^ (N + 1))) (Fin (d ^ (N + 1))) ℂ) :=
          { σ | ∃ τ ∈ convexHull ℝ (⋃ j : Fin M,
              blockProdSet d (n₀ + 1) ((N + 1) / (n₀ + 1)) r₀ (div_mul_add_mod_eq (N + 1) (n₀ + 1))
                (C_net.K_blk j) (C_net.K_rem j)),
              τ ≤ ((Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : ℂ) • σ }
        have hS_ok_conv : Convex ℝ S_ok := by
          rintro σ₁ ⟨τ₁, hτ₁, hle₁⟩ σ₂ ⟨τ₂, hτ₂, hle₂⟩ a b ha hb hab
          refine ⟨a • τ₁ + b • τ₂, (convex_convexHull ℝ _) hτ₁ hτ₂ ha hb hab, ?_⟩
          rw [Matrix.le_iff]
          have hEq : ((Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : ℂ) • (a • σ₁ + b • σ₂) -
              (a • τ₁ + b • τ₂) =
              ((a : ℝ) : ℂ) • (((Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : ℂ) • σ₁ - τ₁) +
              ((b : ℝ) : ℂ) • (((Real.exp (((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : ℂ) • σ₂ - τ₂) := by
            ext i k; simp [Complex.real_smul]; ring
          rw [hEq]
          exact (posSemidef_smul_real (Matrix.le_iff.mp hle₁) ha).add
            (posSemidef_smul_real (Matrix.le_iff.mp hle₂) hb)
        refine iSup₂_le fun σ hσ => ?_
        rw [hA_eq N] at hσ
        obtain ⟨τ, hτ, hle⟩ := convexHull_min (s := { matPow ρ (N + 1) | ρ ∈ S₀ }) (t := S_ok) hgen_le hS_ok_conv hσ
        exact le_trans (iInf₂_le τ hτ) (dMax_le_of_le hle)
      have hnum : (Real.log (M : ℝ) : EReal) + lFwd (H N).A C_net + lBwd (H N).A C_net ≤
          ((Real.log (M : ℝ) + ((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ) : ℝ) : EReal) := by
        calc _ ≤ (Real.log (M : ℝ) : EReal) + (((((N + 1 : ℕ) : ℝ) * Real.log (1 + δ / γ)) : ℝ) : EReal) + 0 :=
              add_le_add (add_le_add le_rfl hfwd_le) hbwd0
          _ = _ := by rw [add_zero, ← EReal.coe_add]
      refine le_trans (EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _)) hnum) ?_
      rw [← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff, add_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))]
    -- Take `limsup_N` (since `log M / (N + 1) → 0`), then `liminf_{n₀}`!
    have hlim_n0 : ∀ n₀ : ℕ, Filter.limsup (fun N => finiteCovDefect (fun k => (H k).A) n₀ N) Filter.atTop ≤
        ((Real.log (1 + δ / γ) : ℝ) : EReal) := fun n₀ => by
      have htend : Filter.Tendsto (fun N : ℕ =>
          ((Real.log (M : ℝ) / ((N + 1 : ℕ) : ℝ) + Real.log (1 + δ / γ) : ℝ) : EReal))
          Filter.atTop (nhds ((Real.log (1 + δ / γ) : ℝ) : EReal)) := by
        have h1 : Filter.Tendsto (fun N : ℕ => Real.log (M : ℝ) / ((N + 1 : ℕ) : ℝ) + Real.log (1 + δ / γ))
            Filter.atTop (nhds (Real.log (1 + δ / γ))) := by
          have h0 : Filter.Tendsto (fun N : ℕ => Real.log (M : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
            simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log (M : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using h0.add tendsto_const_nhds
        exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp h1
      exact le_trans (Filter.limsup_le_limsup (Eventually.of_forall (hdef_le n₀))) (le_of_eq htend.limsup_eq)
    exact le_trans (Filter.liminf_le_liminf (Eventually.of_forall hlim_n0)) (le_of_eq tendsto_const_nhds.liminf_eq)
  -- Let `δ ↓ 0` (`log(1 + δ / γ) → 0`)!
  have htend0 : Filter.Tendsto (fun k : ℕ => ((Real.log (1 + (1 / ((k : ℝ) + 1)) / γ) : ℝ) : EReal))
      Filter.atTop (nhds (0 : EReal)) := by
    have h1 : Filter.Tendsto (fun k : ℕ => Real.log (1 + (1 / ((k : ℝ) + 1)) / γ)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun k : ℕ => 1 + (1 / ((k : ℝ) + 1)) / γ) Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const γ)
      simpa [Real.log_one, Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h0
    exact EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp h1
  exact ge_of_tendsto htend0 (Eventually.of_forall fun k => hfor_δ (1 / ((k : ℝ) + 1)) (by positivity))

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
