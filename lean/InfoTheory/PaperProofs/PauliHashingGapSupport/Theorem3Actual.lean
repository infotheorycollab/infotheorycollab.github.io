import InfoTheory.PaperProofs.PauliHashingGapSupport.PauliStrings
import InfoTheory.PaperProofs.PauliHashingGapSupport.PauliSubsetBound
import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1Inductive

/-!
# Theorem 3 for Actual `n`-Qubit States and Input Uniqueness (Handover Item 6)

Closes Handover Item 6:
- `env_deficit_le_pauli_sum`: proves eq. (9) `L_E ≤ ∑_{k ≠ 0} (bb84R q)^{w(k)} β_k^2` for actual
  `n`-qubit BB84 channel outputs via `relEntropyNat_le_bkmForm` and `logDivDiff_le_inv_sqrt`.
- `theorem3_htri_actual`: proves the weighted `ℓ^2` triangle inequality `htri` for actual `n`-qubit
  states via eigenvalue clipping at `2 / 2^n`, `pauli_parseval`, `random_subset_retention`, and
  `pauli_subset_sum_le` (no marginal-purity hypothesis).
- `theorem3_uniqueness_actual`: full **Theorem 3** (`thm:block`) proving that under criterion (8),
  `maxMixedN n` is the **unique** maximizer of `Core.Quantum.coherentInfoN` on `n`-qubit BB84
  inputs (and combined with `theorem3_simultaneous_range`, holds simultaneously for
  `1 ≤ n ≤ K q^{-3/2} ln(1/q)` for every fixed `0 < K < 1/8` at sufficiently small `q`).
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Helper: `pauliWeight` and BB84 multiplier / overlap identities -/

private theorem bb84_pauliMultiplier_eq (q : ℝ) (a : Fin 4) :
    pauliMultiplier (bb84Law q) a = (1 - 2 * q) ^ pauliWeight a := by
  fin_cases a <;> simp [pauliMultiplier, bb84Law, pauliWeight, Fin.sum_univ_four] <;> ring

private theorem bb84_sqrt_overlap_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : Fin 4) :
    ∑ b : Fin 4, Real.sqrt (bb84Law q b * bb84Law q (pauliXor b a)) =
      (2 * Real.sqrt (q * (1 - q))) ^ pauliWeight a := by
  have h1q : 0 ≤ 1 - q := by linarith
  have hq1q : 0 ≤ q * (1 - q) := mul_nonneg hq0 h1q
  have hA : Real.sqrt ((1 - q) ^ 2 * (q * (1 - q))) = (1 - q) * Real.sqrt (q * (1 - q)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1q]
  have hB : Real.sqrt (q * (1 - q) * (1 - q) ^ 2) = (1 - q) * Real.sqrt (q * (1 - q)) := by
    rw [mul_comm, hA]
  have hC : Real.sqrt (q * (1 - q) * q ^ 2) = q * Real.sqrt (q * (1 - q)) := by
    rw [mul_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0]
  have hD : Real.sqrt (q ^ 2 * (q * (1 - q))) = q * Real.sqrt (q * (1 - q)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq0]
  have hE : Real.sqrt ((1 - q) ^ 2 * q ^ 2) = q * (1 - q) := by
    rw [show (1 - q) ^ 2 * q ^ 2 = (q * (1 - q)) ^ 2 by ring, Real.sqrt_sq hq1q]
  have hF : Real.sqrt (q ^ 2 * (1 - q) ^ 2) = q * (1 - q) := by
    rw [mul_comm, hE]
  fin_cases a
  · simp only [Fin.sum_univ_four, bb84Law, pauliXor, pauliWeight, pow_zero]
    norm_num [pauliXor]
    rw [Real.sqrt_mul_self (sq_nonneg _), Real.sqrt_mul_self hq1q, Real.sqrt_mul_self (sq_nonneg _)]
    ring
  · simp only [Fin.sum_univ_four, bb84Law, pauliXor, pauliWeight, pow_one]
    norm_num [pauliXor]
    linarith [hA, hB, hC, hD]
  · simp only [Fin.sum_univ_four, bb84Law, pauliXor, pauliWeight, pow_one]
    norm_num [pauliXor]
    linarith [hA, hB, hC, hD]
  · simp only [Fin.sum_univ_four, bb84Law, pauliXor, pauliWeight]
    norm_num [pauliXor]
    rw [hE, hF, Real.sqrt_mul_self hq1q, mul_pow, Real.sq_sqrt hq1q]
    ring

/-! ### Equation (9): `L_E ≤ ∑_{k ≠ 0} (bb84R q)^{w(k)} β_k^2` -/

/-- **Equation (9)** of Theorem 3: for any `n`-qubit input `η` to the BB84 channel with
`0 < q < 1/2`, the environment deficit `L_E = D(E^{⊗ n}(η) ‖ τ^{⊗ n})` satisfies
`L_E ≤ ∑_{k ≠ 0} (bb84R q)^{w(k)} * (pauliCoeff n (B^{⊗ n}(η)) k)^2`. -/
theorem env_deficit_le_pauli_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let p := bb84Law q
    let hp_nn := bb84Law_nonneg hq0.le (by linarith)
    let hp_sum := bb84Law_sum q
    let N := pauliQuantumChannel p hp_nn hp_sum
    let ε := channelPowerCompApply N n η.mat
    let β := channelPowerApply N n η.mat
    let τn := Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))
    relEntropyNat ε τn ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
        bb84R q ^ pauliStringWeight k * pauliCoeff n β k ^ 2 := by
  intro p hp_nn hp_sum N ε β τn
  have hp_pos : ∀ a : Fin 4, 0 < p a := by
    intro a; fin_cases a <;> simp [p, bb84Law] <;> nlinarith
  have hprod_pos : ∀ idx : Fin (4 ^ n), 0 < prodProb p n idx := by
    intro idx; exact Finset.prod_pos fun i _ => hp_pos _
  have hprod_sum : ∑ idx : Fin (4 ^ n), prodProb p n idx = 1 :=
    prodProb_sum hp_sum n
  let ε' : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ := ε
  have hε_psd : ε'.PosSemidef := channelPowerCompApply_posSemidef N n η.posSemidef
  have hε_tr : ε'.trace = 1 := (channelPowerCompApply_trace N n η.mat).trans η.trace_one
  -- Step 1: Apply relEntropyNat_le_bkmForm_diag (ResolventHessian.lean) to (ε', τn)!
  have hbkm : relEntropyNat ε' τn ≤
      ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
        Complex.normSq ((ε' - τn) i j) * logDivDiff (prodProb p n i) (prodProb p n j) :=
    relEntropyNat_le_bkmForm_diag ε' hε_psd hε_tr (prodProb p n) hprod_pos hprod_sum
  -- Helper: Kraus product K_s = √(∏ p(s_l)) • P_s
  have hK_eq : ∀ (m : ℕ) (s : Fin m → Fin 4),
      kronPowerMat m (fun l => N.kraus (s l)) =
        ((Real.sqrt (∏ l : Fin m, p (s l)) : ℝ) : ℂ) • pauliString m s := by
    intro m; induction m with
    | zero => intro s; ext r c; fin_cases r; fin_cases c; simp [kronPowerMat, pauliString]
    | succ m ihm =>
      intro s
      change kronMat (kronPowerMat m (fun l => N.kraus (s l.castSucc))) (N.kraus (s (Fin.last m))) =
        ((Real.sqrt (∏ l : Fin (m + 1), p (s l)) : ℝ) : ℂ) •
          kronMat (pauliString m (fun l => s l.castSucc)) (pauliMat (s (Fin.last m)))
      rw [ihm, Fin.prod_univ_castSucc, Real.sqrt_mul (Finset.prod_nonneg fun l _ => hp_nn _)]
      ext r c; simp [kronMat, N, pauliQuantumChannel, Matrix.smul_apply, Complex.real_smul]; ring
  -- Step 2: Bound logDivDiff by 1 / √(p_i p_j), and note (ε' - τn) i i = 0!
  have hdiag_zero : ∀ i : Fin (4 ^ n), (ε' - τn) i i = 0 := by
    intro i
    rw [Matrix.sub_apply]
    simp only [τn, Matrix.diagonal_apply_eq]
    have hKi : kronPowerMat n (fun l => N.kraus (base4Digit n i l)) =
        ((Real.sqrt (∏ l : Fin n, p (base4Digit n i l)) : ℝ) : ℂ) •
          pauliString n (fun l => base4Digit n i l) :=
      hK_eq n (fun l => base4Digit n i l)
    change (kronPowerMat n (fun l => N.kraus (base4Digit n i l)) * η.mat *
      (kronPowerMat n (fun l => N.kraus (base4Digit n i l)))ᴴ).trace - (prodProb p n i : ℂ) = 0
    rw [hKi, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (pauliString_isHermitian n _).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, pauliString_mul_self, Matrix.one_mul,
      η.trace_one, mul_one, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Finset.prod_nonneg fun l _ => hp_nn _)]
    simp [prodProb, p]
  have hstep2 :
      ∑ i : Fin (4 ^ n), ∑ j : Fin (4 ^ n),
        Complex.normSq ((ε' - τn) i j) * logDivDiff (prodProb p n i) (prodProb p n j) ≤
      ∑ i : Fin (4 ^ n), ∑ j ∈ Finset.univ.erase i,
        Real.sqrt (prodProb p n i * prodProb p n j) *
          pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag_zero i, map_zero, zero_mul, zero_add]
    refine Finset.sum_le_sum fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hld := logDivDiff_le_inv_sqrt (hprod_pos i) (hprod_pos j)
    have hnorm : Complex.normSq ((ε' - τn) i j) =
        prodProb p n i * prodProb p n j *
          pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 := by
      have hsub : (ε' - τn) i j = ε' i j := by
        simp [Matrix.sub_apply, τn, Matrix.diagonal_apply_ne _ hij]
      rw [hsub]
      let si := fun l => base4Digit n i l
      let sj := fun l => base4Digit n j l
      obtain ⟨c, hc, hmul⟩ := pauliString_mul_phase_xor n sj si
      have hεij : ε' i j = ((Real.sqrt (prodProb p n i * prodProb p n j) : ℝ) : ℂ) * c *
          (pauliString n (fun l => pauliXor (si l) (sj l)) * η.mat).trace := by
        change (kronPowerMat n (fun l => N.kraus (si l)) * η.mat *
          (kronPowerMat n (fun l => N.kraus (sj l)))ᴴ).trace = _
        rw [hK_eq n si, hK_eq n sj, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          (pauliString_isHermitian n sj).eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [Matrix.trace_mul_cycle, hmul,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hxor_comm : (fun l => pauliXor (sj l) (si l)) = (fun l => pauliXor (si l) (sj l)) := by
          funext l; exact pauliXor_comm (sj l) (si l)
        rw [hxor_comm, ← Complex.ofReal_mul, ← Real.sqrt_mul (Finset.prod_nonneg fun l _ => hp_nn _),
          mul_comm (∏ l : Fin n, p (sj l))]
        simp [prodProb, si, sj, mul_assoc]
      rw [hεij, map_mul, map_mul, Complex.normSq_ofReal,
        Real.mul_self_sqrt (mul_nonneg (hprod_pos i).le (hprod_pos j).le)]
      have hc_norm : Complex.normSq c = 1 := by
        have h1 := congrArg Complex.re hc
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.one_re] at h1
        rw [Complex.normSq_eq_norm_sq]; exact h1
      have htr_norm : Complex.normSq ((pauliString n (fun l => pauliXor (si l) (sj l)) * η.mat).trace) =
          pauliCoeff n η.mat (fun l => pauliXor (si l) (sj l)) ^ 2 := by
        have him := pauliString_trace_mul_im_eq_zero η.posSemidef.isHermitian
          (fun l => pauliXor (si l) (sj l))
        rw [Complex.normSq_apply, him, mul_zero, add_zero, sq]; rfl
      rw [hc_norm, mul_one, htr_norm]
    rw [hnorm]
    calc prodProb p n i * prodProb p n j *
            pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 *
            logDivDiff (prodProb p n i) (prodProb p n j)
        ≤ prodProb p n i * prodProb p n j *
            pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 *
            (1 / Real.sqrt (prodProb p n i * prodProb p n j)) :=
          mul_le_mul_of_nonneg_left hld (mul_nonneg (mul_nonneg (hprod_pos i).le (hprod_pos j).le) (sq_nonneg _))
      _ = Real.sqrt (prodProb p n i * prodProb p n j) *
            pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 := by
          have hpos : 0 < Real.sqrt (prodProb p n i * prodProb p n j) :=
            Real.sqrt_pos.mpr (mul_pos (hprod_pos i) (hprod_pos j))
          have hsq : Real.sqrt (prodProb p n i * prodProb p n j) ^ 2 = prodProb p n i * prodProb p n j :=
            Real.sq_sqrt (mul_nonneg (hprod_pos i).le (hprod_pos j).le)
          rw [mul_one_div, div_eq_iff hpos.ne']
          calc prodProb p n i * prodProb p n j *
                pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2
              = Real.sqrt (prodProb p n i * prodProb p n j) ^ 2 *
                pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 := by
                rw [hsq]
            _ = _ := by ring
  -- Step 3: Reindex (i, j) with j ≠ i by (s, k) with k ≠ 0, factorize ∑_s √(p_s p_{s ⊕ k}),
  -- and express η_k in terms of β_k!
  have hstep3 :
      ∑ i : Fin (4 ^ n), ∑ j ∈ Finset.univ.erase i,
        Real.sqrt (prodProb p n i * prodProb p n j) *
          pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
        bb84R q ^ pauliStringWeight k * pauliCoeff n β k ^ 2 := by
    -- Reindex i, j via base4Equiv n!
    have h1 : ∀ i : Fin (4 ^ n),
        ∑ j ∈ Finset.univ.erase i,
          Real.sqrt (prodProb p n i * prodProb p n j) *
            pauliCoeff n η.mat (fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ^ 2 =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
          Real.sqrt ((∏ l : Fin n, p (base4Equiv n i l)) *
                     (∏ l : Fin n, p (pauliXor (base4Equiv n i l) (k l)))) *
            pauliCoeff n η.mat k ^ 2 := by
      intro i
      refine Finset.sum_bij (fun j _ => fun l => pauliXor (base4Digit n i l) (base4Digit n j l)) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h0
        apply (Finset.mem_erase.mp hj).1
        apply (base4Equiv n).injective
        funext l
        rw [base4Equiv_eq_base4Digit, base4Equiv_eq_base4Digit]
        have hl := congrFun h0 l
        have := congrArg (pauliXor (base4Digit n i l)) hl
        have hxr : ∀ a : Fin 4, pauliXor a 0 = a := fun a => by fin_cases a <;> decide
        simpa [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left, hxr] using this
      · intro j₁ _ j₂ _ heq
        apply (base4Equiv n).injective; funext l
        rw [base4Equiv_eq_base4Digit, base4Equiv_eq_base4Digit]
        have := congrArg (pauliXor (base4Digit n i l)) (congrFun heq l)
        simpa [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left] using this
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        let j := (base4Equiv n).symm (fun l => pauliXor (base4Digit n i l) (k l))
        refine ⟨j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩, ?_⟩
        · intro hji
          apply hk; funext l
          have h1' : base4Digit n j l = base4Digit n i l := by rw [hji]
          have h2' : base4Digit n j l = pauliXor (base4Digit n i l) (k l) := by
            rw [← base4Equiv_eq_base4Digit]; simp [j]
          have := congrArg (pauliXor (base4Digit n i l)) (h1'.symm.trans h2')
          simpa [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left] using this.symm
        · funext l
          have h2' : base4Digit n j l = pauliXor (base4Digit n i l) (k l) := by
            rw [← base4Equiv_eq_base4Digit]; simp [j]
          rw [h2', ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
      · intro j _
        congr 1; congr 1; congr 1
        · unfold prodProb; refine Finset.prod_congr rfl fun l _ => by rw [base4Equiv_eq_base4Digit]
        · unfold prodProb; refine Finset.prod_congr rfl fun l _ => by
            rw [base4Equiv_eq_base4Digit, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    have hreidx : ∑ i : Fin (4 ^ n),
        Real.sqrt ((∏ l : Fin n, p (base4Equiv n i l)) *
                   (∏ l : Fin n, p (pauliXor (base4Equiv n i l) (k l)))) =
        ∑ s : Fin n → Fin 4,
        Real.sqrt ((∏ l : Fin n, p (s l)) * (∏ l : Fin n, p (pauliXor (s l) (k l)))) :=
      Equiv.sum_comp (base4Equiv n)
        (fun s => Real.sqrt ((∏ l : Fin n, p (s l)) * (∏ l : Fin n, p (pauliXor (s l) (k l)))))
    rw [hreidx]
    -- Factorize ∑_s √((∏ p(s l)) * (∏ p(s l ⊕ k l))) = ∏_l ∑_a √(p a * p (a ⊕ k l))!
    have hfac : ∑ s : Fin n → Fin 4,
        Real.sqrt ((∏ l : Fin n, p (s l)) * (∏ l : Fin n, p (pauliXor (s l) (k l)))) =
        (2 * Real.sqrt (q * (1 - q))) ^ pauliStringWeight k := by
      have hterm : ∀ s : Fin n → Fin 4,
          Real.sqrt ((∏ l : Fin n, p (s l)) * (∏ l : Fin n, p (pauliXor (s l) (k l)))) =
          ∏ l : Fin n, Real.sqrt (p (s l) * p (pauliXor (s l) (k l))) := by
        intro s
        rw [← Finset.prod_mul_distrib]
        exact Real.sqrt_prod Finset.univ (fun l _ => mul_nonneg (hp_nn _) (hp_nn _))
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (l : Fin n) (a : Fin 4) => Real.sqrt (p a * p (pauliXor a (k l))))]
      have hinner : ∀ l : Fin n,
          ∑ a : Fin 4, Real.sqrt (p a * p (pauliXor a (k l))) =
            (2 * Real.sqrt (q * (1 - q))) ^ pauliWeight (k l) :=
        fun l => bb84_sqrt_overlap_sum hq0.le (by linarith) (k l)
      rw [Finset.prod_congr rfl fun l _ => hinner l, Finset.prod_pow_eq_pow_sum]; rfl
    rw [hfac]
    -- Relate pauliCoeff n β k = (1 - 2q)^{w(k)} * pauliCoeff n η k!
    have hβ_coeff : pauliCoeff n β k = (1 - 2 * q) ^ pauliStringWeight k * pauliCoeff n η.mat k := by
      rw [pauliCoeff_channelPowerApply p hp_nn hp_sum n η.mat k]
      congr 1
      rw [Finset.prod_congr rfl fun l _ => bb84_pauliMultiplier_eq q (k l),
        Finset.prod_pow_eq_pow_sum]; rfl
    have h12q : (1 - 2 * q) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    conv_rhs =>
      rw [hβ_coeff, mul_pow, ← pow_mul, mul_comm (pauliStringWeight k) 2, pow_mul, ← mul_assoc,
        ← mul_pow]
    unfold bb84R
    rw [div_mul_cancel₀ _ h12q]
  exact hbkm.trans (hstep2.trans_eq hstep3)

/-! ### Eigenvalue clipping and `htri` for actual `n`-qubit states -/

/-- Weighted `ℓ^2` triangle inequality (`htri`) for actual `n`-qubit BB84 states
(discharging both `htri` and the marginal-purity hypothesis of `random_subset_retention`). -/
theorem theorem3_htri_actual {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (n : ℕ) (η : DensityMatrix (2 ^ n)) (hr1 : bb84R q ≤ 1) :
    let p := bb84Law q
    let hp_nn := bb84Law_nonneg hq0.le (by linarith)
    let hp_sum := bb84Law_sum q
    let N := pauliQuantumChannel p hp_nn hp_sum
    let L_B := relEntropyNat (channelPowerApply N n η.mat) (maxMixedN n).mat
    let L_E := relEntropyNat (channelPowerCompApply N n η.mat)
      (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ)))
    Real.sqrt L_E ≤
      2 * Real.sqrt (bb84R q * L_B) +
        Real.sqrt ((1 + bb84R q) ^ n) * L_B / Real.log 2 := by
  intro p hp_nn hp_sum N L_B L_E
  let β := channelPowerApply N n η.mat
  have hβ_psd : β.PosSemidef := channelPowerApply_posSemidef N n η.posSemidef
  have hβ_tr : β.trace = 1 := (channelPowerApply_trace N n η.mat).trans η.trace_one
  have hβH : β.IsHermitian := hβ_psd.isHermitian
  let U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := hβH.eigenvectorUnitary
  have hU_U' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hβH.eigenvectorUnitary.2
  have hU_U : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hβH.eigenvectorUnitary.2
  let lam : Fin (2 ^ n) → ℝ := hβH.eigenvalues
  have hlam_nn : ∀ i, 0 ≤ lam i := hβ_psd.eigenvalues_nonneg
  have hlam_sum : ∑ i : Fin (2 ^ n), lam i = 1 := by
    have h1 := congrArg Complex.re hβH.trace_eq_sum_eigenvalues
    rw [hβ_tr, Complex.one_re, Complex.re_sum] at h1
    simpa [lam] using h1.symm
  have hβ_spec : β = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hβH.spectral_theorem
  have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  -- Express L_B = (1 / 2^n) ∑_i klScalar (2^n * lam i)!
  have hLB_eq : L_B = (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), klScalar ((2 ^ n : ℝ) * lam i) := by
    rw [show L_B = -vnEntropyNat β + (n : ℝ) * Real.log 2 from relEntropyNat_maxMixedN_eq n hβ_tr]
    have hSβ : vnEntropyNat β = -∑ i : Fin (2 ^ n), lam i * Real.log (lam i) := by
      rw [hβ_spec]; unfold vnEntropyNat
      rw [matEntropy_unitary_conj U hU_U']
      have := vnEntropyNat_diag lam hlam_nn hlam_sum
      simpa [vnEntropyNat, shannonEntNat, Finset.sum_neg_distrib] using this
    rw [hSβ]
    have hsum_kl : ∑ i : Fin (2 ^ n), klScalar ((2 ^ n : ℝ) * lam i) =
        (2 ^ n : ℝ) * (∑ i : Fin (2 ^ n), lam i * Real.log (lam i) + (n : ℝ) * Real.log 2) := by
      have hterm : ∀ i : Fin (2 ^ n),
          klScalar ((2 ^ n : ℝ) * lam i) =
            (2 ^ n : ℝ) * (lam i * Real.log (lam i)) +
            ((2 ^ n : ℝ) * ((n : ℝ) * Real.log 2)) * lam i - (2 ^ n : ℝ) * lam i + 1 := by
        intro i; unfold klScalar
        by_cases h0 : lam i = 0
        · simp [h0]
        · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
          rw [Real.log_mul h2n_pos.ne' hpos.ne', Real.log_pow]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hlam_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast; ring
    rw [hsum_kl]; field_simp [h2n_pos.ne']
  have hLB_nn : 0 ≤ L_B := by
    rw [hLB_eq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => klScalar_nonneg (mul_nonneg h2n_pos.le (hlam_nn i)))
  -- Define clipped part C and tail T = β - C!
  let cEig : Fin (2 ^ n) → ℝ := fun i => min (lam i) (2 / (2 ^ n : ℝ))
  let tEig : Fin (2 ^ n) → ℝ := fun i => max (lam i - 2 / (2 ^ n : ℝ)) 0
  have hct_sum : ∀ i, cEig i + tEig i = lam i := fun i => by
    dsimp [cEig, tEig]; rcases le_total (lam i) (2 / (2 ^ n : ℝ)) with h | h <;> simp [h]
  let C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := U * Matrix.diagonal (fun i => (cEig i : ℂ)) * Uᴴ
  let T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := U * Matrix.diagonal (fun i => (tEig i : ℂ)) * Uᴴ
  have hβ_eq_CT : β = C + T := by
    rw [hβ_spec]
    dsimp [C, T]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp [← Complex.ofReal_add, hct_sum i]
    · simp [hij]
  have hC_H : C.IsHermitian := by
    dsimp [C]; rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hT_psd : T.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => (tEig i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      rw [Complex.le_def]; exact ⟨le_max_right _ _, rfl⟩
    exact hd.mul_mul_conjTranspose_same U
  have hT_H : T.IsHermitian := hT_psd.isHermitian
  -- Clipping bound on C: ∑_{k ≠ 0} r^{w(k)} C_k^2 ≤ 4 * r * L_B!
  have hr0 : 0 ≤ bb84R q := by
    unfold bb84R; exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hC_bound :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
        bb84R q ^ pauliStringWeight k * pauliCoeff n C k ^ 2 ≤ 4 * bb84R q * L_B := by
    let D := C - (maxMixedN n).mat
    have hD_H : D.IsHermitian := hC_H.sub (maxMixedN n).posSemidef.isHermitian
    have hD_coeff : ∀ k : Fin n → Fin 4, k ≠ (fun _ => 0) → pauliCoeff n D k = pauliCoeff n C k := by
      intro k hk
      unfold pauliCoeff D
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have h0 : (pauliString n k * (maxMixedN n).mat).trace = 0 := by
        have h1 : (maxMixedN n).mat = (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) • pauliString n (fun _ => 0) := by
          rw [pauliString_zero]; rfl
        rw [h1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliString_trace_mul, if_neg hk, mul_zero]
      rw [h0, Complex.zero_re, sub_zero]
    have h1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
          bb84R q ^ pauliStringWeight k * pauliCoeff n C k ^ 2 ≤
        bb84R q * ∑ k : Fin n → Fin 4, pauliCoeff n D k ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
              bb84R q ^ pauliStringWeight k * pauliCoeff n C k ^ 2
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
              bb84R q * pauliCoeff n D k ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkne : k ≠ fun _ => 0 := (Finset.mem_filter.mp hk).2
            rw [hD_coeff k hkne]
            have hw_ge1 : 1 ≤ pauliStringWeight k := by
              have hex : ∃ i : Fin n, k i ≠ 0 := by
                by_contra hall; push_neg at hall; exact hkne (funext hall)
              rcases hex with ⟨i, hi⟩
              have hwi : 1 ≤ pauliWeight (k i) := by
                generalize k i = a at hi ⊢; fin_cases a <;> simp_all [pauliWeight]
              unfold pauliStringWeight
              exact le_trans hwi (Finset.single_le_sum (fun j _ => Nat.zero_le (pauliWeight (k j))) (Finset.mem_univ i))
            have hpow : bb84R q ^ pauliStringWeight k ≤ bb84R q := by
              simpa using pow_le_pow_of_le_one hr0 hr1 hw_ge1
            exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ ≤ ∑ k : Fin n → Fin 4, bb84R q * pauliCoeff n D k ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg hr0 (sq_nonneg _)
    have hD_tr2 : (2 ^ n : ℝ) * ((D * D).trace).re ≤ 4 * L_B := by
      have hD_spec : D = U * Matrix.diagonal (fun i => ((cEig i - 1 / (2 ^ n : ℝ) : ℝ) : ℂ)) * Uᴴ := by
        dsimp [D, C]
        have hI : (maxMixedN n).mat = U * Matrix.diagonal (fun _ => (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ)) * Uᴴ := by
          have h1 : Matrix.diagonal (fun _ : Fin (2 ^ n) => (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ)) =
              (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
            ext i j; by_cases h : i = j <;> simp [h]
          rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_U]; rfl
        rw [hI, ← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have htr2 : ((D * D).trace).re = ∑ i : Fin (2 ^ n), (cEig i - 1 / (2 ^ n : ℝ)) ^ 2 := by
        let Dd : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
          Matrix.diagonal (fun i => ((cEig i - 1 / (2 ^ n : ℝ) : ℝ) : ℂ))
        have hDD : D * D = U * (Dd * Dd) * Uᴴ := by
          calc D * D = (U * Dd * Uᴴ) * (U * Dd * Uᴴ) := by rw [hD_spec]
            _ = U * Dd * (Uᴴ * U) * Dd * Uᴴ := by simp only [Matrix.mul_assoc]
            _ = U * (Dd * Dd) * Uᴴ := by rw [hU_U', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have hD2 : (D * D).trace = (Matrix.diagonal (fun i => (((cEig i - 1 / (2 ^ n : ℝ)) ^ 2 : ℝ) : ℂ))).trace := by
          rw [hDD, Matrix.trace_mul_cycle, hU_U', Matrix.one_mul]
          dsimp only [Dd]; rw [Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; funext i; push_cast; ring
        rw [hD2, Matrix.trace_diagonal, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
      rw [htr2, hLB_eq, Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hclip := clip_quad_bound (mul_nonneg h2n_pos.le (hlam_nn i))
      have heq : (2 ^ n : ℝ) * (cEig i - 1 / (2 ^ n : ℝ)) ^ 2 =
          (1 / (2 ^ n : ℝ)) * (min ((2 ^ n : ℝ) * lam i) 2 - 1) ^ 2 := by
        have hmin : min ((2 ^ n : ℝ) * lam i) 2 = (2 ^ n : ℝ) * cEig i := by
          dsimp [cEig]
          rw [mul_min_of_nonneg _ _ h2n_pos.le]
          congr 1; field_simp [h2n_pos.ne']
        rw [hmin]; field_simp [h2n_pos.ne']
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hclip (by positivity : 0 ≤ 1 / (2 ^ n : ℝ))
      linarith
    rw [pauli_parseval hD_H] at h1
    nlinarith [mul_le_mul_of_nonneg_left hD_tr2 hr0]
  -- Clipping bound on T: Tr(T).re ≤ L_B / ln 2 and ∑_{k ≠ 0} r^{w(k)} T_k^2 ≤ (1 + r)^n * (L_B / ln 2)^2!
  have hT_tr_re : T.trace.re = ∑ i : Fin (2 ^ n), tEig i := by
    have htr : T.trace = (Matrix.diagonal (fun i => (tEig i : ℂ))).trace := by
      dsimp [T]; rw [Matrix.trace_mul_cycle, hU_U', Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hT_tr_le : T.trace.re ≤ L_B / Real.log 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog2, hT_tr_re, hLB_eq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have htail := clip_tail_bound (mul_nonneg h2n_pos.le (hlam_nn i))
    have hteq : tEig i = (1 / (2 ^ n : ℝ)) * max ((2 ^ n : ℝ) * lam i - 2) 0 := by
      dsimp [tEig]
      rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 1 / (2 ^ n : ℝ)), mul_zero]
      congr 1; field_simp [h2n_pos.ne']
    rw [hteq]
    have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 1 / (2 ^ n : ℝ))
    linarith
  have hT_bound :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
        bb84R q ^ pauliStringWeight k * pauliCoeff n T k ^ 2 ≤
      (1 + bb84R q) ^ n * (L_B / Real.log 2) ^ 2 := by
    have hT_tr_nn : 0 ≤ T.trace.re := by
      rw [hT_tr_re]; exact Finset.sum_nonneg fun i _ => le_max_right _ _
    by_cases hT0 : T.trace.re = 0
    · have ht0 : ∀ i, tEig i = 0 := fun i => by
        have hsum0 : ∑ j : Fin (2 ^ n), tEig j = 0 := hT_tr_re ▸ hT0
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right _ _).mp hsum0 i (Finset.mem_univ i)
      have hT_zero : T = 0 := by
        dsimp [T]; have : Matrix.diagonal (fun i => (tEig i : ℂ)) = 0 := by
          ext i j; by_cases h : i = j <;> simp [h, ht0]
        rw [this, Matrix.mul_zero, Matrix.zero_mul]
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
          bb84R q ^ pauliStringWeight k * pauliCoeff n T k ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp [hT_zero, pauliCoeff]
      rw [hsum0]; positivity
    · have hT_pos : 0 < T.trace.re := lt_of_le_of_ne hT_tr_nn (Ne.symm hT0)
      let ω_mat : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := (((1 / T.trace.re) : ℝ) : ℂ) • T
      have hω_psd : ω_mat.PosSemidef := hT_psd.smul (by positivity)
      have hω_tr : ω_mat.trace = 1 := by
        have hT_im : T.trace.im = 0 := by
          have htr : T.trace = (Matrix.diagonal (fun i => (tEig i : ℂ))).trace := by
            dsimp [T]; rw [Matrix.trace_mul_cycle, hU_U', Matrix.one_mul]
          rw [htr, Matrix.trace_diagonal, Complex.im_sum]; simp
        have hT_eqC : T.trace = (T.trace.re : ℂ) := Complex.ext rfl (by simp [hT_im])
        have hmul1 : (1 / T.trace.re) * T.trace.re = 1 := by field_simp [hT_pos.ne']
        dsimp [ω_mat]; rw [Matrix.trace_smul, Complex.real_smul]
        conv_lhs => rhs; rw [hT_eqC]
        rw [← Complex.ofReal_mul, hmul1, Complex.ofReal_one]
      let ω : DensityMatrix (2 ^ n) := ⟨ω_mat, hω_psd, hω_tr⟩
      have hcoeff_scale : ∀ k : Fin n → Fin 4,
          pauliCoeff n T k = T.trace.re * pauliCoeff n ω.mat k := by
        intro k; unfold pauliCoeff ω; dsimp [ω_mat]
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hT_pos.ne']
      have hret := random_subset_retention hr0 hr1 (fun k => pauliCoeff n ω.mat k ^ 2)
        (fun k => sq_nonneg _) (fun A => by
          have hfilt : Finset.univ.filter (fun k : Fin n → Fin 4 => pauliStringSupp k ⊆ A) =
              Finset.univ.filter (fun k : Fin n → Fin 4 => ∀ i : Fin n, i ∉ A → k i = 0) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pauliStringSupp,
              Finset.subset_iff]
            constructor
            · intro h i hi; by_contra hne; exact hi (h hne)
            · intro h i hi; by_contra hni; exact hi (h i hni)
          rw [hfilt]; exact pauli_subset_sum_le ω A)
      calc ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0),
              bb84R q ^ pauliStringWeight k * pauliCoeff n T k ^ 2
          ≤ ∑ k : Fin n → Fin 4, bb84R q ^ pauliStringWeight k * pauliCoeff n T k ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun k => mul_nonneg (pow_nonneg hr0 _) (sq_nonneg _)
        _ = T.trace.re ^ 2 * ∑ k : Fin n → Fin 4,
              bb84R q ^ pauliStringWeight k * pauliCoeff n ω.mat k ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            rw [hcoeff_scale k, mul_pow]; ring
        _ ≤ T.trace.re ^ 2 * (1 + bb84R q) ^ n :=
            mul_le_mul_of_nonneg_left hret (sq_nonneg _)
        _ ≤ (L_B / Real.log 2) ^ 2 * (1 + bb84R q) ^ n := by
            gcongr
        _ = (1 + bb84R q) ^ n * (L_B / Real.log 2) ^ 2 := mul_comm _ _
  -- Step 4: Combine env_deficit_le_pauli_sum with Minkowski's inequality on C + T!
  have hLE_le := env_deficit_le_pauli_sum hq0 hq1 n η
  let S := Finset.univ.filter (fun k : Fin n → Fin 4 => k ≠ fun _ => 0)
  let a : (Fin n → Fin 4) → ℝ := fun k => Real.sqrt (bb84R q ^ pauliStringWeight k) * pauliCoeff n C k
  let b : (Fin n → Fin 4) → ℝ := fun k => Real.sqrt (bb84R q ^ pauliStringWeight k) * pauliCoeff n T k
  have hab : ∀ k : Fin n → Fin 4,
      bb84R q ^ pauliStringWeight k * pauliCoeff n β k ^ 2 = (a k + b k) ^ 2 := by
    intro k
    have hlin : pauliCoeff n β k = pauliCoeff n C k + pauliCoeff n T k := by
      unfold pauliCoeff; rw [hβ_eq_CT, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    rw [hlin]
    dsimp [a, b]
    rw [← mul_add, mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
  have hmink : Real.sqrt (∑ k ∈ S, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ S, a k ^ 2) + Real.sqrt (∑ k ∈ S, b k ^ 2) := by
    have hnn_a : 0 ≤ ∑ k ∈ S, a k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hnn_b : 0 ≤ ∑ k ∈ S, b k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hcs : (∑ k ∈ S, a k * b k) ^ 2 ≤ (∑ k ∈ S, a k ^ 2) * (∑ k ∈ S, b k ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq S a b
    have hcs_sqrt : ∑ k ∈ S, a k * b k ≤ Real.sqrt (∑ k ∈ S, a k ^ 2) * Real.sqrt (∑ k ∈ S, b k ^ 2) := by
      rw [← Real.sqrt_mul hnn_a]
      exact Real.le_sqrt_of_sq_le hcs
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hexp : ∑ k ∈ S, (a k + b k) ^ 2 =
        (∑ k ∈ S, a k ^ 2) + 2 * (∑ k ∈ S, a k * b k) + (∑ k ∈ S, b k ^ 2) := by
      have : ∀ k, (a k + b k) ^ 2 = a k ^ 2 + 2 * (a k * b k) + b k ^ 2 := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, add_sq, Real.sq_sqrt hnn_a, Real.sq_sqrt hnn_b]
    linarith
  have ha_sq : ∑ k ∈ S, a k ^ 2 ≤ 4 * bb84R q * L_B := by
    have h1 : ∀ k, a k ^ 2 = bb84R q ^ pauliStringWeight k * pauliCoeff n C k ^ 2 := fun k => by
      dsimp [a]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
    simp_rw [h1]; exact hC_bound
  have hb_sq : ∑ k ∈ S, b k ^ 2 ≤ (1 + bb84R q) ^ n * (L_B / Real.log 2) ^ 2 := by
    have h1 : ∀ k, b k ^ 2 = bb84R q ^ pauliStringWeight k * pauliCoeff n T k ^ 2 := fun k => by
      dsimp [b]; rw [mul_pow, Real.sq_sqrt (pow_nonneg hr0 _)]
    simp_rw [h1]; exact hT_bound
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc Real.sqrt L_E
      ≤ Real.sqrt (∑ k ∈ S, (a k + b k) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hLE_le' : L_E ≤ ∑ k ∈ S, bb84R q ^ pauliStringWeight k * pauliCoeff n β k ^ 2 := hLE_le
        simpa [hab] using hLE_le'
    _ ≤ Real.sqrt (∑ k ∈ S, a k ^ 2) + Real.sqrt (∑ k ∈ S, b k ^ 2) := hmink
    _ ≤ Real.sqrt (4 * bb84R q * L_B) + Real.sqrt ((1 + bb84R q) ^ n * (L_B / Real.log 2) ^ 2) :=
        add_le_add (Real.sqrt_le_sqrt ha_sq) (Real.sqrt_le_sqrt hb_sq)
    _ = 2 * Real.sqrt (bb84R q * L_B) + Real.sqrt ((1 + bb84R q) ^ n) * L_B / Real.log 2 := by
        have h1 : Real.sqrt (4 * bb84R q * L_B) = 2 * Real.sqrt (bb84R q * L_B) := by
          rw [show 4 * bb84R q * L_B = 2 ^ 2 * (bb84R q * L_B) by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have h2 : Real.sqrt ((1 + bb84R q) ^ n * (L_B / Real.log 2) ^ 2) =
            Real.sqrt ((1 + bb84R q) ^ n) * L_B / Real.log 2 := by
          rw [Real.sqrt_mul (pow_nonneg (by linarith) n),
            Real.sqrt_sq (div_nonneg hLB_nn hlog2.le), mul_div_assoc]
        rw [h1, h2]

/-! ### Full Theorem 3: Unique maximizer `η = maxMixedN n` -/

/-- **Theorem 3** (`thm:block`, actual `n`-qubit uniqueness):
For BB84 with `0 < q ≤ 10^{-3}`, if criterion (8) holds for block length `n`, then
`maxMixedN n` is the **unique** maximizer of `Core.Quantum.coherentInfoN` on `n`-qubit inputs:
any `η : DensityMatrix (2^n)` with `coherentInfoN N n η ≥ coherentInfoN N n (maxMixedN n)`
satisfies `η = maxMixedN n`. -/
theorem theorem3_uniqueness_actual (hF : FrenkelDivIntegral) (hDPI : PartialTraceDPI)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (n : ℕ)
    (hcrit : 2 * Real.sqrt (bb84R q) +
      Real.sqrt ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) /
        Real.log 2 < 1)
    (η : DensityMatrix (2 ^ n))
    (hge : coherentInfoN (pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)) n (maxMixedN n) ≤
      coherentInfoN (pauliQuantumChannel (bb84Law q) (bb84Law_nonneg hq0.le (by linarith)) (bb84Law_sum q)) n η) :
    η = maxMixedN n := by
  let p := bb84Law q
  let hp_nn := bb84Law_nonneg hq0.le (by linarith)
  let hp_sum := bb84Law_sum q
  let N := pauliQuantumChannel p hp_nn hp_sum
  let β := channelPowerApply N n η.mat
  let L_B := relEntropyNat β (maxMixedN n).mat
  let L_E := relEntropyNat (channelPowerCompApply N n η.mat)
    (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ)))
  have hU_nn : 0 ≤ theorem1U q (4 * q + q ^ 2) := by
    unfold theorem1U; positivity
  have hr0 : 0 ≤ bb84R q := by
    unfold bb84R; exact div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hr1 : bb84R q ≤ 1 := by
    have hsqrt_lt : Real.sqrt (bb84R q) < 1 / 2 := by
      have hnn : 0 ≤ Real.sqrt ((n : ℝ) * theorem1U q (4 * q + q ^ 2) * (1 + bb84R q) ^ n / q ^ 2) / Real.log 2 :=
        div_nonneg (Real.sqrt_nonneg _) (Real.log_pos (by norm_num)).le
      linarith
    have hsq : bb84R q < 1 / 4 := by
      have := mul_lt_mul'' hsqrt_lt hsqrt_lt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.mul_self_sqrt hr0] at this; linarith
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Gain G = (ln 2) coherentInfoN N n η - n R_hash ≥ 0!
  have hmax_coh : Real.log 2 * coherentInfoN N n (maxMixedN n) = (n : ℝ) * hashingRate p :=
    coherentInfoN_pauli_maxMixedN p hp_nn hp_sum n
  have hG_nn : 0 ≤ Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p := by
    have := mul_le_mul_of_nonneg_left hge hlog2.le
    linarith
  -- Equation (2): G = L_E - L_B!
  have heq2 : Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p = L_E - L_B :=
    eq_gain_core_general p hp_nn hp_sum n η
  -- Theorem 1 block bound: G + q^2 L_B ≤ n U, so L_B ≤ n U / q^2!
  have hblk := theorem1_block_bb84_actual hF hDPI hq0 hq1 n η
  have hLB_le : L_B ≤ (n : ℝ) * theorem1U q (4 * q + q ^ 2) / q ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hq0)]; linarith
  have hβ_psd : β.PosSemidef := channelPowerApply_posSemidef N n η.posSemidef
  have hβ_tr : β.trace = 1 := (channelPowerApply_trace N n η.mat).trans η.trace_one
  have hmax_pd : (maxMixedN n).mat.PosDef := by
    have h1 : (maxMixedN n).mat = (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := rfl
    rw [h1]; exact Matrix.PosDef.one.smul (by positivity)
  have hLB_nn : 0 ≤ L_B := relEntropyNat_nonneg hβ_psd hmax_pd (hβ_tr.trans (maxMixedN n).trace_one.symm)
  have hLE_nn : 0 ≤ L_E := by linarith
  have htri := theorem3_htri_actual hq0 (by linarith) n η hr1
  -- Force L_B = 0 via theorem3_criterion_forces_zero!
  have hLB_zero : L_B = 0 :=
    theorem3_criterion_forces_zero hq0 hr0 hU_nn hLB_nn hLE_nn (by linarith) hLB_le htri hcrit
  -- Deduce β = maxMixedN n from L_B = 0!
  have hβ_eq : β = (maxMixedN n).mat := by
    have hβH := hβ_psd.isHermitian
    let U := (hβH.eigenvectorUnitary : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    have hU_U' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hβH.eigenvectorUnitary.2
    have hU_U : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hβH.eigenvectorUnitary.2
    let lam := hβH.eigenvalues
    have hlam_nn : ∀ i, 0 ≤ lam i := hβ_psd.eigenvalues_nonneg
    have hlam_sum : ∑ i : Fin (2 ^ n), lam i = 1 := by
      have h1 := congrArg Complex.re hβH.trace_eq_sum_eigenvalues
      rw [hβ_tr, Complex.one_re, Complex.re_sum] at h1
      simpa [lam] using h1.symm
    have hβ_spec : β = U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using hβH.spectral_theorem
    have h2n_pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hLB_kl : L_B = (1 / (2 ^ n : ℝ)) * ∑ i : Fin (2 ^ n), klScalar ((2 ^ n : ℝ) * lam i) := by
      rw [show L_B = -vnEntropyNat β + (n : ℝ) * Real.log 2 from relEntropyNat_maxMixedN_eq n hβ_tr]
      have hSβ : vnEntropyNat β = -∑ i : Fin (2 ^ n), lam i * Real.log (lam i) := by
        rw [hβ_spec]; unfold vnEntropyNat
        rw [matEntropy_unitary_conj U hU_U']
        have := vnEntropyNat_diag lam hlam_nn hlam_sum
        simpa [vnEntropyNat, shannonEntNat, Finset.sum_neg_distrib] using this
      rw [hSβ]
      have hsum_kl : ∑ i : Fin (2 ^ n), klScalar ((2 ^ n : ℝ) * lam i) =
          (2 ^ n : ℝ) * (∑ i : Fin (2 ^ n), lam i * Real.log (lam i) + (n : ℝ) * Real.log 2) := by
        have hterm : ∀ i : Fin (2 ^ n),
            klScalar ((2 ^ n : ℝ) * lam i) =
              (2 ^ n : ℝ) * (lam i * Real.log (lam i)) +
              ((2 ^ n : ℝ) * ((n : ℝ) * Real.log 2)) * lam i - (2 ^ n : ℝ) * lam i + 1 := by
          intro i; unfold klScalar
          by_cases h0 : lam i = 0
          · simp [h0]
          · have hpos : 0 < lam i := lt_of_le_of_ne (hlam_nn i) (Ne.symm h0)
            rw [Real.log_mul h2n_pos.ne' hpos.ne', Real.log_pow]; ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hlam_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; ring
      rw [hsum_kl]; field_simp [h2n_pos.ne']
    rw [hLB_zero] at hLB_kl
    have hsum0 : ∑ i : Fin (2 ^ n), klScalar ((2 ^ n : ℝ) * lam i) = 0 := by
      have := mul_eq_zero.mp hLB_kl.symm
      exact this.resolve_left (by positivity)
    have hlam_eq : ∀ i : Fin (2 ^ n), lam i = 1 / (2 ^ n : ℝ) := by
      intro i
      have hkl0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        klScalar_nonneg (mul_nonneg h2n_pos.le (hlam_nn j))).mp hsum0 i (Finset.mem_univ i)
      have h1 := (klScalar_eq_zero_iff (mul_nonneg h2n_pos.le (hlam_nn i))).mp hkl0
      field_simp [h2n_pos.ne']; linarith
    rw [hβ_spec]
    have hdiag : Matrix.diagonal (fun i : Fin (2 ^ n) => (lam i : ℂ)) =
        (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) := by
      ext i j; by_cases h : i = j <;> simp [h, hlam_eq]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_U]; rfl
  -- Deduce η = maxMixedN n from Pauli completeness and nonvanishing multipliers (1 - 2q)^{w(k)} > 0!
  have hη_mat : η.mat = (maxMixedN n).mat := by
    rw [pauli_reconstruct n η.mat, pauli_reconstruct n (maxMixedN n).mat]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hcoeff_eq : pauliCoeff n η.mat k = pauliCoeff n (maxMixedN n).mat k := by
      have h1 := pauliCoeff_channelPowerApply p hp_nn hp_sum n η.mat k
      have h2 := pauliCoeff_channelPowerApply p hp_nn hp_sum n (maxMixedN n).mat k
      have hmaxB : channelPowerApply N n (maxMixedN n).mat = (maxMixedN n).mat :=
        channelPowerApply_pauli_maxMixedN p hp_nn hp_sum n
      have hmult_ne : (∏ i : Fin n, pauliMultiplier p (k i)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        rw [bb84_pauliMultiplier_eq q (k i)]
        exact pow_ne_zero _ (by linarith)
      have hβ_eq' : pauliCoeff n (channelPowerApply N n η.mat) k =
          pauliCoeff n (channelPowerApply N n (maxMixedN n).mat) k := by
        rw [hmaxB]; exact congrArg (fun M => pauliCoeff n M k) hβ_eq
      rw [h1, h2] at hβ_eq'
      exact mul_left_cancel₀ hmult_ne hβ_eq'
    have him1 := pauliString_trace_mul_im_eq_zero η.posSemidef.isHermitian k
    have him2 := pauliString_trace_mul_im_eq_zero (maxMixedN n).posSemidef.isHermitian k
    exact Complex.ext hcoeff_eq (him1.trans him2.symm)
  cases η; cases hm : maxMixedN n
  simp only [hm] at hη_mat
  congr

end

end InfoTheory.PaperProofs.PauliHashingGap