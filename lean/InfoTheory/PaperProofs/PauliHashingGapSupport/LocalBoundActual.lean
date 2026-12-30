import InfoTheory.PaperProofs.PauliHashingGapSupport.LocalSpectralExpand

/-!
# Theorem 1: One-Site Local Inequality for Actual States and Channels

Closes Handover Item 1: proves `D_E - (1 - q^2) D_B ≤ theorem1U q d` for every actual
bipartite state `ρ : DensityMatrix (2 * m)` (`0 < m`) and every Pauli law (BB84 or general
Pauli with arbitrary, possibly vanishing error proportions) with `0 < q ≤ 10^{-3}`,
conditional only on the cited Frenkel (2023, Theorem 6) integral representation
(`FrenkelDivIntegral`).

Discharges `hDE_DB_le` completely via:
1. Unitary diagonalization of `σ = partialTraceA ρ` and support restriction to `supp(σ)`
   and `{i : Fin 4 | 0 < p i}`.
2. Application of `lemma2_matrices` to both `(B ⊗ id)(ρ)` and `(E ⊗ id)(ρ)`.
3. Exact spectral expansions of `H` and `T` at both outputs (`forms_pauliBExt_diag` and
   `forms_pauliEExtSub_diag`), paired with `bb84_shift_bounds` / `genPauli_shift_bounds`,
   `three_regime_pointwise`, `exp_neg_mul_pos_sub_le`, and `pauliContraction_col_normSq_le_one`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- Concrete one-site receiver divergence `D_B = D((B ⊗ id_m)(ρ) ‖ π ⊗ ρ_R)`. -/
def localDivB (p : Fin 4 → ℝ) (m : ℕ) (ρ : DensityMatrix (2 * m)) : ℝ :=
  relEntropyNat (pauliBExt p m ρ.mat) (kronMat maxMixed2 (partialTraceA ρ.mat))

/-- Concrete one-site environment divergence `D_E = D((E ⊗ id_m)(ρ) ‖ diag(p) ⊗ ρ_R)`. -/
def localDivE (p : Fin 4 → ℝ) (m : ℕ) (ρ : DensityMatrix (2 * m)) : ℝ :=
  relEntropyNat (pauliEExt p m ρ.mat)
    (kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (partialTraceA ρ.mat))

/-! ### Pauli product phase identity for environment entries -/

/-- For any `i, j : Fin 4`, `P_j * P_i = α * P_{i ⊕ j}` for a unit-modulus complex phase `α`. -/
theorem pauliMat_mul_eq_phase_xor (i j : Fin 4) :
    ∃ α : ℂ, Complex.normSq α = 1 ∧ pauliMat j * pauliMat i = α • pauliMat (pauliXor i j) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨-Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨-Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨-Complex.I, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩
  · exact ⟨1, by simp, by ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat, pauliXor, pauliI, pauliX, pauliY, pauliZ, Fin.sum_univ_two, Matrix.mul_apply]⟩

/-- Exact squared modulus of an off-diagonal `(i, j)` block entry of `(E ⊗ id)(ρ) - diag(p) ⊗ σ`:
equals `p_i * p_j * |(J_{i ⊕ j})_{a b}|^2` for `i ≠ j`, and `0` for `i = j`. -/
theorem pauliEExt_sub_target_normSq {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i)
    {m : ℕ} (hm : 0 < m) (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (i j : Fin 4) (a b : Fin m) :
    let r : Fin (4 * m) := ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩
    let c : Fin (4 * m) := ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩
    Complex.normSq ((pauliEExt p m ρ -
      kronMat (Matrix.diagonal (fun x => (p x : ℂ))) (partialTraceA ρ)) r c) =
      if i = j then 0 else p i * p j * Complex.normSq (pauliModeBlock ρ (pauliXor i j) a b) := by
  intro r c
  have hdivmod : ∀ (x : Fin 4) (u : Fin m), (x.1 * m + u.1) / m = x.1 ∧ (x.1 * m + u.1) % m = u.1 := by
    intro x u
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt u.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]⟩
  simp only [Matrix.sub_apply, pauliEExt, kronMat, Matrix.of_apply, Matrix.diagonal_apply,
    r, c, (hdivmod i a).1, (hdivmod i a).2, (hdivmod j b).1, (hdivmod j b).2]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, pauliMat_mul_self, Matrix.one_apply, Real.sqrt_mul_self (hp i)]
    have hsum : ∑ u : Fin 2, ∑ v : Fin 2, (if u = v then (1 : ℂ) else 0) *
        ρ ⟨v.1 * m + a.1, by nlinarith [v.2, a.2]⟩ ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩ =
        partialTraceA ρ a b := by
      unfold partialTraceA
      simp only [Matrix.of_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hsum, sub_self, map_zero]
  · simp only [hij, ↓reduceIte, zero_mul, sub_zero]
    rcases pauliMat_mul_eq_phase_xor i j with ⟨α, hα, hP⟩
    rw [hP]
    have hsum : ∑ u : Fin 2, ∑ v : Fin 2, (α • pauliMat (pauliXor i j)) u v *
        ρ ⟨v.1 * m + a.1, by nlinarith [v.2, a.2]⟩ ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩ =
        α * pauliModeBlock ρ (pauliXor i j) a b := by
      have hpm : pauliModeBlock ρ (pauliXor i j) a b =
          ∑ u : Fin 2, ∑ v : Fin 2, pauliMat (pauliXor i j) u v *
            ρ ⟨v.1 * m + a.1, by nlinarith [v.2, a.2]⟩ ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩ := by
        unfold pauliModeBlock partialTraceA
        simp only [Matrix.of_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun u _ => ?_
        let e2 : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
        rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single a]
        · have he2 : e2 (v, a) = ⟨v.1 * m + a.1, by nlinarith [v.2, a.2]⟩ := by
            ext; simp [e2, finProdFinEquiv]; ring
          rw [he2]
          have hdiv_u : (u.1 * m + a.1) / m = u.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add]
          have hmod_u : (u.1 * m + a.1) % m = a.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
          have hdiv_v : (v.1 * m + a.1) / m = v.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add]
          have hmod_v : (v.1 * m + a.1) % m = a.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
          simp [kronMat, Matrix.one_apply, hdiv_u, hmod_u, hdiv_v, hmod_v]
        · intro x _ hxa
          have he2 : e2 (v, x) = ⟨v.1 * m + x.1, by nlinarith [v.2, x.2]⟩ := by
            ext; simp [e2, finProdFinEquiv]; ring
          rw [he2]
          have hne' : a.1 % m ≠ x.1 % m := by
            rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt x.2]
            exact fun h => hxa (Fin.ext h.symm)
          simp [kronMat, Matrix.one_apply, hne']
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hpm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsum, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, hα, one_mul,
      Real.mul_self_sqrt (mul_nonneg (hp i) (hp j))]

/-! ### Local Theorem 1 for diagonal strictly positive marginal `σ = diag(s)` -/

private theorem localDivB_lb_diag {m : ℕ} (hm : 0 < m)
    {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    (ρ : DensityMatrix (2 * m))
    (s : Fin m → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_sum : ∑ j : Fin m, s j = 1)
    (hmarg : partialTraceA ρ.mat = Matrix.diagonal (fun j => (s j : ℂ)))
    (hFrenkel : FrenkelDivIntegral) :
    (∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
      ∑ j : Fin m, ∑ l : Fin m,
        Complex.normSq (pauliModeBlock ρ.mat k.succ j l) * logDivDiff (s j) (s l)) / 2 -
    (35 / 100 : ℝ) * (∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
      ∑ j : Fin m, ∑ l : Fin m,
        Complex.normSq (pauliModeBlock ρ.mat k.succ j l) * (2 / (s j + s l))) ≤
    localDivB p m ρ := by
  let V_B := pauliBExt p m ρ.mat
  let W_B := kronMat maxMixed2 (partialTraceA ρ.mat)
  have hVB_psd : V_B.PosSemidef := pauliBExt_posSemidef hp_nn ρ.posSemidef
  have hWB_pd : W_B.PosDef := by
    have hdiag : W_B = Matrix.diagonal (fun idx : Fin (2 * m) =>
        ((s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ / 2 : ℝ) : ℂ)) := by
      ext r c
      simp only [W_B, hmarg, kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      by_cases hrc : r = c
      · subst hrc; simp; ring
      · simp only [hrc, ↓reduceIte]
        by_cases hdiv : r.1 / m = c.1 / m
        · have hmod : r.1 % m ≠ c.1 % m := by
            intro hmod; apply hrc; ext
            have hr := Nat.div_add_mod r.1 m
            have hc := Nat.div_add_mod c.1 m
            rw [hdiv, hmod] at hr
            linarith
          have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
            fun h => hmod (congrArg Fin.val h)
          simp [hfin]
        · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
              ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro idx
    rw [Complex.lt_def]
    exact ⟨half_pos (hs_pos _), rfl⟩
  have hVB_tr : V_B.trace = W_B.trace := by
    have hWB_tr : W_B.trace = 1 := by
      rw [kronMat_trace, hmarg, Matrix.trace_diagonal]
      have h1 : maxMixed2.trace = 1 := by
        simp [maxMixed2, Matrix.trace, Matrix.diag]
      rw [h1, one_mul, ← Complex.ofReal_sum, hs_sum, Complex.ofReal_one]
    have hVB_tr1 : V_B.trace = 1 := by
      unfold V_B pauliBExt
      rw [Matrix.trace_sum]
      have hterm : ∀ i : Fin 4,
          ((p i : ℂ) • (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ.mat *
            kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))).trace = (p i : ℂ) := by
        intro i
        rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_cycle, kronMat_mul,
          pauliMat_mul_self, Matrix.mul_one, kronMat_one, Matrix.one_mul, ρ.trace_one, mul_one]
      simp_rw [hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]
    rw [hVB_tr1, hWB_tr]
  have h4WB : ((4 : ℂ) • W_B - V_B).PosSemidef := by
    have hB_target : pauliBExt p m (kronMat maxMixed2 (partialTraceA ρ.mat)) = W_B := by
      unfold pauliBExt W_B
      have hterm : ∀ i : Fin 4,
          kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) *
            kronMat maxMixed2 (partialTraceA ρ.mat) *
            kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) =
          kronMat maxMixed2 (partialTraceA ρ.mat) := by
        intro i
        rw [kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one]
        congr 1
        unfold maxMixed2
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, pauliMat_mul_self]
      simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_smul]
    have hlin : (4 : ℂ) • W_B - V_B =
        pauliBExt p m ((4 : ℂ) • kronMat maxMixed2 (partialTraceA ρ.mat) - ρ.mat) := by
      unfold V_B pauliBExt
      simp_rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
        Finset.sum_sub_distrib]
      have h4 : ∑ i : Fin 4, (p i : ℂ) • ((4 : ℂ) •
          (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) *
            kronMat maxMixed2 (partialTraceA ρ.mat) *
            kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))) = (4 : ℂ) • W_B := by
        rw [← hB_target]; unfold pauliBExt
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_comm]
      rw [h4]
    rw [hlin]
    exact pauliBExt_posSemidef hp_nn (posSemidef_le_four_kron_maxMixed ρ.posSemidef)
  have hlem2_B := lemma2_matrices hVB_psd hWB_pd hVB_tr h4WB
    (hFrenkel V_B W_B hVB_psd hWB_pd hVB_tr h4WB)
  have hforms_B := forms_pauliBExt_diag hp_sum ρ.mat s hs_pos hmarg
  have hlog4_le : Real.log 4 / 4 ≤ 35 / 100 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith [log_two_lt_point_seven]
  have hTB_nn : 0 ≤ arithFormMat W_B (V_B - W_B) := by
    rw [hforms_B.2]
    refine Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) <|
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (Complex.normSq_nonneg _) (div_nonneg (by norm_num) (add_pos (hs_pos j) (hs_pos l)).le)
  unfold localDivB
  have h1 : bkmFormMat W_B (V_B - W_B) / 2 - (35 / 100 : ℝ) * arithFormMat W_B (V_B - W_B) ≤
      relEntropyNat V_B W_B := by
    linarith [hlem2_B.1, mul_le_mul_of_nonneg_right hlog4_le hTB_nn]
  rw [hforms_B.1, hforms_B.2] at h1
  exact h1

private theorem localDivE_ub_diag {m : ℕ} (hm : 0 < m)
    {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (ρ : DensityMatrix (2 * m))
    (s : Fin m → ℝ) (hs_pos : ∀ j, 0 < s j)
    (hmarg : partialTraceA ρ.mat = Matrix.diagonal (fun j => (s j : ℂ)))
    (hFrenkel : FrenkelDivIntegral) :
    localDivE p m ρ ≤
    (∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
        (gEnv p k.succ (Real.log (s b / s a)) / s b)) / 2 +
    (55 / 100 : ℝ) * (∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
        (fEnv p k.succ (Real.log (s b / s a)) / s b)) := by
  let V_E := pauliEExt p m ρ.mat
  let wE : Fin (4 * m) → ℝ := fun idx =>
    p ⟨idx.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ * s ⟨idx.1 % m, Nat.mod_lt _ hm⟩
  have hwE_nn : ∀ idx, 0 ≤ wE idx := fun idx => mul_nonneg (hp_nn _) (hs_pos _).le
  let W_E := kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (partialTraceA ρ.mat)
  have hWE_diag : W_E = Matrix.diagonal (fun idx => (wE idx : ℂ)) := by
    ext r c
    simp only [W_E, hmarg, kronMat, Matrix.of_apply, Matrix.diagonal_apply, wE]
    by_cases hrc : r = c
    · subst hrc; simp
    · simp only [hrc, ↓reduceIte]
      by_cases hdiv : r.1 / m = c.1 / m
      · have hmod : r.1 % m ≠ c.1 % m := by
          intro hmod; apply hrc; ext
          have hr := Nat.div_add_mod r.1 m
          have hc := Nat.div_add_mod c.1 m
          rw [hdiv, hmod] at hr
          linarith
        have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
          fun h => hmod (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) ≠
            ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        simp [hfin]
  have hVE_psd : V_E.PosSemidef := pauliEExt_posSemidef hp_nn ρ.posSemidef
  have hVE_supp : ∀ r c : Fin (4 * m), wE r = 0 ∨ wE c = 0 → V_E r c = 0 := by
    intro r c hrc
    have hmul0 : p ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
        p ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ = 0 := by
      rcases hrc with hr | hc
      · have hpr : p ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ = 0 :=
          (mul_eq_zero.mp hr).resolve_right (hs_pos _).ne'
        rw [hpr, zero_mul]
      · have hpc : p ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ = 0 :=
          (mul_eq_zero.mp hc).resolve_right (hs_pos _).ne'
        rw [hpc, mul_zero]
    simp [V_E, pauliEExt, hmul0]
  -- Support-restricted matrices V_E_sub, W_E_sub on Fin S.card
  let S := Finset.univ.filter (fun idx : Fin (4 * m) => 0 < wE idx)
  let e : Fin S.card ↪o Fin (4 * m) := S.orderEmbOfFin rfl
  let V_E_sub : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.of fun a b => V_E (e a) (e b)
  let W_E_sub : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.diagonal (fun a => (wE (e a) : ℂ))
  have hDE_restrict : localDivE p m ρ = relEntropyNat V_E_sub W_E_sub := by
    unfold localDivE
    rw [show kronMat (Matrix.diagonal (fun i => (p i : ℂ))) (partialTraceA ρ.mat) =
      Matrix.diagonal (fun idx => (wE idx : ℂ)) from hWE_diag]
    exact relEntropyNat_support_restrict hVE_psd wE hwE_nn hVE_supp
  have he_pos : ∀ a : Fin S.card, 0 < wE (e a) := fun a => by
    have hmem : e a ∈ S := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨a, rfl⟩
    exact (Finset.mem_filter.mp hmem).2
  have hWE_sub_pd : W_E_sub.PosDef := by
    rw [Matrix.posDef_diagonal_iff]; intro a
    rw [Complex.lt_def]; exact ⟨he_pos a, rfl⟩
  have hVE_sub_psd : V_E_sub.PosSemidef := by
    let M : Matrix (Fin (4 * m)) (Fin S.card) ℂ := Matrix.of fun i a => if i = e a then 1 else 0
    have heq : V_E_sub = Mᴴ * V_E * M := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, V_E_sub, Matrix.of_apply]
      rw [Finset.sum_eq_single (e b)]
      · rw [Finset.sum_eq_single (e a)]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using hVE_psd.conjTranspose_mul_mul_same M
  have hVE_sub_tr : V_E_sub.trace = W_E_sub.trace := by
    simp only [Matrix.trace, Matrix.diag, V_E_sub, W_E_sub, Matrix.of_apply, Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h0 := pauliEExt_sub_target_normSq hp_nn hm ρ.mat
      ⟨(e a).1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
      ⟨(e a).1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
      ⟨(e a).1 % m, Nat.mod_lt _ hm⟩
      ⟨(e a).1 % m, Nat.mod_lt _ hm⟩
    have hidx_lt : (e a).1 / m * m + (e a).1 % m < 4 * m := by
      rw [mul_comm, Nat.div_add_mod]; exact (e a).2
    have hidx : (⟨(e a).1 / m * m + (e a).1 % m, hidx_lt⟩ : Fin (4 * m)) = e a := by
      ext; simp [mul_comm, Nat.div_add_mod]
    simp only [↓reduceIte] at h0
    have h0' : Complex.normSq ((V_E - W_E) (e a) (e a)) = 0 := by
      convert h0 using 3 <;> exact hidx.symm
    have hsub0 : (V_E - W_E) (e a) (e a) = 0 := Complex.normSq_eq_zero.mp h0'
    have hsub1 : V_E (e a) (e a) = W_E (e a) (e a) := sub_eq_zero.mp hsub0
    rw [hsub1, hWE_diag, Matrix.diagonal_apply_eq]
  have h4WE_sub : ((4 : ℂ) • W_E_sub - V_E_sub).PosSemidef := by
    have hE_target : pauliEExt p m (kronMat maxMixed2 (partialTraceA ρ.mat)) = W_E := by
      ext r c
      simp only [pauliEExt, W_E, kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      have hdiv2 : ∀ (u : Fin 2) (a : Fin m) (hlt : u.1 * m + a.1 < 2 * m),
          (⟨(u.1 * m + a.1) / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) = u := by
        intro u a hlt; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add]
      have hmod2 : ∀ (u : Fin 2) (a : Fin m),
          (⟨(u.1 * m + a.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = a := by
        intro u a; apply Fin.ext; dsimp only
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]
      have hsum : ∑ u : Fin 2, ∑ v : Fin 2,
          (pauliMat ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
            pauliMat ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩) u v *
            ((1 / 2 : ℝ) : ℂ) * (if v = u then (1 : ℂ) else 0) *
              partialTraceA ρ.mat ⟨r.1 % m, Nat.mod_lt _ hm⟩ ⟨c.1 % m, Nat.mod_lt _ hm⟩ =
          ((1 / 2 : ℝ) : ℂ) *
            (pauliMat ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
              pauliMat ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩).trace *
            partialTraceA ρ.mat ⟨r.1 % m, Nat.mod_lt _ hm⟩ ⟨c.1 % m, Nat.mod_lt _ hm⟩ := by
        simp only [Matrix.trace, Matrix.diag, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, mul_one]; ring
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ u) h
      have hrew : ∑ u : Fin 2, ∑ v : Fin 2,
          (pauliMat ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
            pauliMat ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩) u v *
            (((1 / 2 : ℝ) : ℂ) *
              (if (⟨(v.1 * m + r.1 % m) / m,
                    Nat.div_lt_of_lt_mul (by nlinarith [v.2, Nat.mod_lt r.1 hm])⟩ : Fin 2) =
                  ⟨(u.1 * m + c.1 % m) / m,
                    Nat.div_lt_of_lt_mul (by nlinarith [u.2, Nat.mod_lt c.1 hm])⟩
               then (1 : ℂ) else 0) *
              partialTraceA ρ.mat ⟨(v.1 * m + r.1 % m) % m, Nat.mod_lt _ hm⟩
                ⟨(u.1 * m + c.1 % m) % m, Nat.mod_lt _ hm⟩) =
          ((1 / 2 : ℝ) : ℂ) *
            (pauliMat ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
              pauliMat ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩).trace *
            partialTraceA ρ.mat ⟨r.1 % m, Nat.mod_lt _ hm⟩ ⟨c.1 % m, Nat.mod_lt _ hm⟩ := by
        rw [← hsum]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hdiv2 v ⟨r.1 % m, Nat.mod_lt _ hm⟩ (by nlinarith [v.2, Nat.mod_lt r.1 hm]),
            hdiv2 u ⟨c.1 % m, Nat.mod_lt _ hm⟩ (by nlinarith [u.2, Nat.mod_lt c.1 hm]),
            hmod2 v ⟨r.1 % m, Nat.mod_lt _ hm⟩,
            hmod2 u ⟨c.1 % m, Nat.mod_lt _ hm⟩]
        ring
      rw [hrew, pauliMat_trace_mul]
      by_cases h : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) =
          ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
      · rw [h, if_pos rfl, if_pos rfl, Real.sqrt_mul_self (hp_nn _)]; push_cast; ring
      · have h' : (⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 4) ≠
            ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ := Ne.symm h
        simp [h, h']
    have h4WE : ((4 : ℂ) • W_E - V_E).PosSemidef := by
      have hlin : (4 : ℂ) • W_E - V_E =
          pauliEExt p m ((4 : ℂ) • kronMat maxMixed2 (partialTraceA ρ.mat) - ρ.mat) := by
        rw [← hE_target]
        ext r c
        simp only [Matrix.sub_apply, Matrix.smul_apply, V_E, pauliEExt, Matrix.of_apply, smul_eq_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hlin]
      exact pauliEExt_posSemidef hp_nn (posSemidef_le_four_kron_maxMixed ρ.posSemidef)
    let M : Matrix (Fin (4 * m)) (Fin S.card) ℂ := Matrix.of fun i a => if i = e a then 1 else 0
    have heq : (4 : ℂ) • W_E_sub - V_E_sub = Mᴴ * ((4 : ℂ) • W_E - V_E) * M := by
      ext a b
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        M, V_E_sub, W_E_sub, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (e b)]
      · rw [Finset.sum_eq_single (e a)]
        · rw [hWE_diag]; by_cases hab : a = b
          · subst hab; simp
          · have hne : e a ≠ e b := fun h => hab (e.injective h)
            simp [hab, hne]
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy; simp [hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using h4WE.conjTranspose_mul_mul_same M
  have hlem2_E := lemma2_matrices hVE_sub_psd hWE_sub_pd hVE_sub_tr h4WE_sub
    (hFrenkel V_E_sub W_E_sub hVE_sub_psd hWE_sub_pd hVE_sub_tr h4WE_sub)
  have hforms_E := bkmFormMat_arithFormMat_diag (fun a => wE (e a)) he_pos (V_E_sub - W_E_sub)
  -- Expand bkmForm and arithForm of (V_E_sub - W_E_sub) in terms of gEnv and fEnv:
  have hE_sum : ∀ (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ),
      (∀ (i j : Fin 4) (a b : Fin m), 0 < p i → 0 < p j →
        p i * p j * φ (p i * s a) (p j * s b) =
        p i * (ψ (Real.log (s b / s a) + Real.log (p j / p i)) / s b)) →
      ∑ x : Fin S.card, ∑ y : Fin S.card,
        Complex.normSq ((V_E_sub - W_E_sub) x y) * φ (wE (e x)) (wE (e y)) =
      ∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
        Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
          ((∑ i : Fin 4, if 0 < p i * p (pauliXor i k.succ) then
              p i * ψ (Real.log (s b / s a) + Real.log (p (pauliXor i k.succ) / p i))
            else 0) / s b) := by
    intro φ ψ hφ
    -- Reindex Fin S.card to S ⊆ Fin (4 * m), then extend to all Fin (4 * m) (since off-S terms vanish).
    have hsub_to_full :
        ∑ x : Fin S.card, ∑ y : Fin S.card,
          Complex.normSq ((V_E_sub - W_E_sub) x y) * φ (wE (e x)) (wE (e y)) =
        ∑ r ∈ S, ∑ c ∈ S,
          Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c) := by
      refine Finset.sum_nbij (fun x => e x) ?_ ?_ ?_ ?_
      · intro x _; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨x, rfl⟩
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro r hr; have : r ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hr
        rcases this with ⟨x, rfl⟩; exact ⟨x, Finset.mem_univ x, rfl⟩
      · intro x _
        refine Finset.sum_nbij (fun y => e y) ?_ ?_ ?_ ?_
        · intro y _; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨y, rfl⟩
        · intro y₁ _ y₂ _ h; exact e.injective h
        · intro c hc; have : c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hc
          rcases this with ⟨y, rfl⟩; exact ⟨y, Finset.mem_univ y, rfl⟩
        · intro y _
          congr 2
          simp only [Matrix.sub_apply, V_E_sub, W_E_sub, Matrix.of_apply, hWE_diag]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : e x ≠ e y := fun h => hxy (e.injective h)
            simp [hxy, hne]
    rw [hsub_to_full]
    -- Convert ∑ r ∈ S, ∑ c ∈ S to ∑ r, ∑ c with if 0 < wE r ∧ 0 < wE c
    have hfull_eq :
        ∑ r ∈ S, ∑ c ∈ S, Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c) =
        ∑ r : Fin (4 * m), ∑ c : Fin (4 * m),
          if 0 < wE r ∧ 0 < wE c then Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c) else 0 := by
      symm
      calc ∑ r : Fin (4 * m), ∑ c : Fin (4 * m),
              (if 0 < wE r ∧ 0 < wE c then Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c) else 0)
          = ∑ r : Fin (4 * m), (if 0 < wE r then
              (∑ c ∈ S, Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c)) else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases hr : 0 < wE r
            · simp only [hr, true_and, ↓reduceIte, S, Finset.sum_filter]
            · simp [hr]
        _ = ∑ r ∈ S, ∑ c ∈ S, Complex.normSq ((V_E - W_E) r c) * φ (wE r) (wE c) := by
            simp [S, Finset.sum_filter]
    rw [hfull_eq]
    let e4 : Fin 4 × Fin m ≃ Fin (4 * m) := finProdFinEquiv
    have hreidx : ∀ f : Fin (4 * m) → ℝ,
        ∑ idx : Fin (4 * m), f idx =
        ∑ i : Fin 4, ∑ a : Fin m, f ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩ := by
      intro f
      rw [← Equiv.sum_comp e4, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      congr 1; ext; simp [e4, finProdFinEquiv]; ring
    have hdivmod : ∀ (i : Fin 4) (a : Fin m),
        (i.1 * m + a.1) / m = i.1 ∧ (i.1 * m + a.1) % m = a.1 := by
      intro i a
      exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]⟩
    rw [hreidx]; simp_rw [hreidx]
    -- Reorder to ∑ a, ∑ b, ∑ i, ∑ j and substitute j = pauliXor i k.succ
    have hterm_simp : ∀ (i j : Fin 4) (a b : Fin m),
        (if 0 < wE ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩ ∧
            0 < wE ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩ then
          Complex.normSq ((V_E - W_E) ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩
                                      ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩) *
          φ (wE ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩)
            (wE ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩)
         else 0) =
        if i = j then 0 else
        if 0 < p i * p j then
          Complex.normSq (pauliModeBlock ρ.mat (pauliXor i j) a b) *
            (p i * (ψ (Real.log (s b / s a) + Real.log (p j / p i)) / s b))
        else 0 := by
      intro i j a b
      have hwi : wE ⟨i.1 * m + a.1, by nlinarith [i.2, a.2]⟩ = p i * s a := by
        simp [wE, (hdivmod i a).1, (hdivmod i a).2]
      have hwj : wE ⟨j.1 * m + b.1, by nlinarith [j.2, b.2]⟩ = p j * s b := by
        simp [wE, (hdivmod j b).1, (hdivmod j b).2]
      rw [hwi, hwj]
      have hns := pauliEExt_sub_target_normSq hp_nn hm ρ.mat i j a b
      dsimp only at hns
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte] at hns ⊢
        split_ifs
        · change Complex.normSq ((pauliEExt p m ρ.mat -
            kronMat (Matrix.diagonal (fun x => (p x : ℂ))) (partialTraceA ρ.mat)) _ _) * _ = 0
          rw [hns, zero_mul]
        · rfl
      · simp only [hij, ↓reduceIte]
        have hpos_iff : (0 < p i * s a ∧ 0 < p j * s b) ↔ 0 < p i * p j := by
          constructor
          · rintro ⟨h1, h2⟩
            have hpi : 0 < p i := (mul_pos_iff_of_pos_right (hs_pos a)).mp h1
            have hpj : 0 < p j := (mul_pos_iff_of_pos_right (hs_pos b)).mp h2
            exact mul_pos hpi hpj
          · intro h12
            have hpi : 0 < p i := by
              by_contra hle; have h0 : p i = 0 := le_antisymm (not_lt.mp hle) (hp_nn i)
              rw [h0, zero_mul] at h12; exact lt_irrefl 0 h12
            have hpj : 0 < p j := by
              by_contra hle; have h0 : p j = 0 := le_antisymm (not_lt.mp hle) (hp_nn j)
              rw [h0, mul_zero] at h12; exact lt_irrefl 0 h12
            exact ⟨mul_pos hpi (hs_pos a), mul_pos hpj (hs_pos b)⟩
        by_cases h12 : 0 < p i * p j
        · rw [if_pos (hpos_iff.mpr h12), if_pos h12]
          have hpi : 0 < p i := (mul_pos_iff_of_pos_right (hs_pos a)).mp (hpos_iff.mpr h12).1
          have hpj : 0 < p j := (mul_pos_iff_of_pos_right (hs_pos b)).mp (hpos_iff.mpr h12).2
          change Complex.normSq ((pauliEExt p m ρ.mat -
            kronMat (Matrix.diagonal (fun x => (p x : ℂ))) (partialTraceA ρ.mat)) _ _) *
            φ (p i * s a) (p j * s b) = _
          rw [hns, if_neg hij, mul_assoc, mul_comm (Complex.normSq _), ← mul_assoc,
            hφ i j a b hpi hpj, mul_comm]
        · rw [if_neg (mt hpos_iff.mp h12), if_neg h12]
    simp_rw [hterm_simp]
    -- Reindex j ↦ k = pauliXor i j (k ≠ 0 ↔ j ≠ i)
    have hreidx_j : ∀ (i : Fin 4) (a b : Fin m),
        ∑ j : Fin 4, (if i = j then 0 else
          if 0 < p i * p j then
            Complex.normSq (pauliModeBlock ρ.mat (pauliXor i j) a b) *
              (p i * (ψ (Real.log (s b / s a) + Real.log (p j / p i)) / s b))
          else 0) =
        ∑ k : Fin 3,
          if 0 < p i * p (pauliXor i k.succ) then
            Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
              (p i * (ψ (Real.log (s b / s a) + Real.log (p (pauliXor i k.succ) / p i)) / s b))
          else 0 := by
      intro i a b
      let exor : Fin 4 ≃ Fin 4 := ⟨fun k => pauliXor i k, fun j => pauliXor i j,
        fun k => by dsimp only; rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left],
        fun j => by dsimp only; rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]⟩
      rw [← Equiv.sum_comp exor, Fin.sum_univ_succ]
      have h0 : exor 0 = i := by simp [exor, pauliXor_zero_right]
      rw [h0, if_pos rfl, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : i ≠ pauliXor i k.succ := by
        intro h
        have := congrArg (pauliXor i) h
        rw [pauliXor_self, ← pauliXor_assoc, pauliXor_self, pauliXor_zero_left] at this
        exact Fin.succ_ne_zero k this.symm
      have hxor : pauliXor i (pauliXor i k.succ) = k.succ := by
        rw [← pauliXor_assoc, pauliXor_self, pauliXor_zero_left]
      dsimp only [exor, Equiv.coe_fn_mk]
      rw [if_neg hne, hxor]
    -- Bubble ∑ i, ∑ a, ∑ j, ∑ b → ∑ k, ∑ a, ∑ b, ∑ i
    conv_lhs => arg 2; ext i; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext a; arg 2; ext b; rw [hreidx_j i a b]
    -- Move ∑ k outmost, ∑ i innermost (without swapping a and b!)
    conv_lhs => arg 2; ext i; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hE_bkm : bkmFormMat W_E_sub (V_E_sub - W_E_sub) =
      ∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
        Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
          (gEnv p k.succ (Real.log (s b / s a)) / s b) := by
    rw [hforms_E.1]
    have h := hE_sum logDivDiff gFn (fun i j a b hpi hpj => by
      rw [logDivDiff_eq_gFn (mul_pos hpi (hs_pos a)) (mul_pos hpj (hs_pos b))]
      have hlog : Real.log ((p j * s b) / (p i * s a)) =
          Real.log (s b / s a) + Real.log (p j / p i) := by
        rw [show (p j * s b) / (p i * s a) = (s b / s a) * (p j / p i) by ring,
          Real.log_mul (div_pos (hs_pos b) (hs_pos a)).ne' (div_pos hpj hpi).ne']
      rw [hlog]; field_simp [hpj.ne', (hs_pos b).ne'])
    simpa [bkmForm, gEnv] using h
  have hE_arith : arithFormMat W_E_sub (V_E_sub - W_E_sub) =
      ∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
        Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
          (fEnv p k.succ (Real.log (s b / s a)) / s b) := by
    rw [hforms_E.2]
    have h := hE_sum (fun x y => 2 / (x + y)) fFn (fun i j a b hpi hpj => by
      rw [arithWeight_eq_fFn (mul_pos hpi (hs_pos a)) (mul_pos hpj (hs_pos b))]
      have hlog : Real.log ((p j * s b) / (p i * s a)) =
          Real.log (s b / s a) + Real.log (p j / p i) := by
        rw [show (p j * s b) / (p i * s a) = (s b / s a) * (p j / p i) by ring,
          Real.log_mul (div_pos (hs_pos b) (hs_pos a)).ne' (div_pos hpj hpi).ne']
      rw [hlog]; field_simp [hpj.ne', (hs_pos b).ne'])
    unfold fEnv
    rw [← h]
    unfold arithForm
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hlog2_le : (Real.log 2 + 3 / 2) / 4 ≤ 55 / 100 := by
    linarith [log_two_lt_point_seven]
  have hTE_nn : 0 ≤ arithFormMat W_E_sub (V_E_sub - W_E_sub) := by
    rw [hforms_E.2]; unfold arithForm
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      div_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (add_pos (he_pos x) (he_pos y)).le
  rw [hDE_restrict, ← hE_bkm, ← hE_arith]
  linarith [hlem2_E.2, mul_le_mul_of_nonneg_right hlog2_le hTE_nn]

/-- **Theorem 1 local inequality for diagonal strictly positive marginal `σ = diag(s)`**:
given `FrenkelDivIntegral`, for any Pauli law `p` satisfying the shift and multiplier bounds
with parameters `(q, d, w)`, `localDivE p m ρ - (1 - q^2) * localDivB p m ρ ≤ theorem1U q d`. -/
theorem theorem1_local_diag_pos {m : ℕ} (hm : 0 < m)
    {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : Fin 4, p i = 1)
    {q d : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 1000) (hd : 0 < d)
    (w : Fin 3 → ℝ) (hw_ge1 : ∀ k, 1 ≤ w k) (hw_sum : ∑ k : Fin 3, w k ≤ 4)
    (hshift_g : ∀ k : Fin 3, ∀ y, gEnv p k.succ y ≤ gFn (y - w k * Real.log ((1 - q) / q)) + 28 / 1000)
    (hshift_f : ∀ k : Fin 3, ∀ y, fEnv p k.succ y ≤ 2 * (Real.exp (y - w k * Real.log ((1 - q) / q)) + 2 / 1000))
    (hbk_lo : ∀ k : Fin 3, 991 / 1000 ≤ (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2)
    (hbk_le1 : ∀ k : Fin 3, (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 ≤ 1)
    (hbk_hi : ∀ k : Fin 3, 1 - (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 ≤ w k * d)
    (ρ : DensityMatrix (2 * m))
    (s : Fin m → ℝ) (hs_pos : ∀ j, 0 < s j) (hs_sum : ∑ j : Fin m, s j = 1)
    (hmarg : partialTraceA ρ.mat = Matrix.diagonal (fun j => (s j : ℂ)))
    (hFrenkel : FrenkelDivIntegral) :
    localDivE p m ρ - (1 - q ^ 2) * localDivB p m ρ ≤ theorem1U q d := by
  have h1q2_nn : 0 ≤ 1 - q ^ 2 := by nlinarith only [hq0, hq1]
  have hDE_ub := localDivE_ub_diag hm hp_nn ρ s hs_pos hmarg hFrenkel
  have hDB_lb := localDivB_lb_diag hm hp_nn hp_sum ρ s hs_pos hs_sum hmarg hFrenkel
  have hcomb : localDivE p m ρ - (1 - q ^ 2) * localDivB p m ρ ≤
      ∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
        (Complex.normSq (pauliModeBlock ρ.mat k.succ a b) / s b) *
          (gEnv p k.succ (Real.log (s b / s a)) / 2 +
            55 / 100 * fEnv p k.succ (Real.log (s b / s a)) -
            (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 *
              (gFn (Real.log (s b / s a)) / 2 - 35 / 100 * fFn (Real.log (s b / s a)))) := by
    have hstep : localDivE p m ρ - (1 - q ^ 2) * localDivB p m ρ ≤
        ((∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
          Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
            (gEnv p k.succ (Real.log (s b / s a)) / s b)) / 2 +
          55 / 100 * (∑ k : Fin 3, ∑ a : Fin m, ∑ b : Fin m,
            Complex.normSq (pauliModeBlock ρ.mat k.succ a b) *
              (fEnv p k.succ (Real.log (s b / s a)) / s b))) -
        (1 - q ^ 2) * ((∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
          ∑ j : Fin m, ∑ l : Fin m,
            Complex.normSq (pauliModeBlock ρ.mat k.succ j l) * logDivDiff (s j) (s l)) / 2 -
          35 / 100 * (∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
            ∑ j : Fin m, ∑ l : Fin m,
              Complex.normSq (pauliModeBlock ρ.mat k.succ j l) * (2 / (s j + s l)))) := by
      linarith [hDE_ub, mul_le_mul_of_nonneg_left hDB_lb h1q2_nn]
    refine hstep.trans (le_of_eq ?_)
    rw [mul_sub]
    simp only [Finset.sum_div, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [logDivDiff_eq_gFn (hs_pos a) (hs_pos b), arithWeight_eq_fFn (hs_pos a) (hs_pos b)]
    ring
  -- 5. Apply symmetry (a, b) ↔ (b, a) to orient s_a ≤ s_b, bound each oriented term by
  -- the NONNEGATIVE upper bound (w_k * d / 2) * max (y - Ystar) 0, and sum using contraction!
  let a_param := Real.log ((1 - q) / q)
  let Ystar := (a_param - 5) / d
  -- Symmetry of the (a, b) summand under swapping a ↔ b:
  have hsym_term : ∀ (k : Fin 3) (a b : Fin m),
      (Complex.normSq (pauliModeBlock ρ.mat k.succ b a) / s a) *
        (gEnv p k.succ (Real.log (s a / s b)) / 2 +
          55 / 100 * fEnv p k.succ (Real.log (s a / s b)) -
          (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 *
            (gFn (Real.log (s a / s b)) / 2 - 35 / 100 * fFn (Real.log (s a / s b)))) =
      (Complex.normSq (pauliModeBlock ρ.mat k.succ a b) / s b) *
        (gEnv p k.succ (Real.log (s b / s a)) / 2 +
          55 / 100 * fEnv p k.succ (Real.log (s b / s a)) -
          (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 *
            (gFn (Real.log (s b / s a)) / 2 - 35 / 100 * fFn (Real.log (s b / s a)))) := by
    intro k a b
    have hJ_sym : Complex.normSq (pauliModeBlock ρ.mat k.succ b a) =
        Complex.normSq (pauliModeBlock ρ.mat k.succ a b) := by
      have hH := pauliModeBlock_isHermitian ρ.posSemidef.isHermitian k.succ
      have hba : pauliModeBlock ρ.mat k.succ b a = star (pauliModeBlock ρ.mat k.succ a b) := by
        have := congrFun (congrFun hH.eq b) a
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hba, Complex.star_def, Complex.normSq_conj]
    have hg_sym : gFn (Real.log (s a / s b)) / s a = gFn (Real.log (s b / s a)) / s b := by
      rw [← logDivDiff_eq_gFn (hs_pos b) (hs_pos a), logDivDiff_symm,
        logDivDiff_eq_gFn (hs_pos a) (hs_pos b)]
    have hf_sym : fFn (Real.log (s a / s b)) / s a = fFn (Real.log (s b / s a)) / s b := by
      rw [← arithWeight_eq_fFn (hs_pos b) (hs_pos a), add_comm (s b) (s a),
        arithWeight_eq_fFn (hs_pos a) (hs_pos b)]
    have hgE_sym : gEnv p k.succ (Real.log (s a / s b)) / s a =
        gEnv p k.succ (Real.log (s b / s a)) / s b := by
      unfold gEnv
      rw [Finset.sum_div, Finset.sum_div]
      let exor : Fin 4 ≃ Fin 4 := ⟨fun i => pauliXor i k.succ, fun i => pauliXor i k.succ,
        fun i => by dsimp only; rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right],
        fun i => by dsimp only; rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right]⟩
      rw [← Equiv.sum_comp exor]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxor2 : pauliXor (exor i) k.succ = i := by
        dsimp only [exor, Equiv.coe_fn_mk]
        rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right]
      simp only [hxor2]
      dsimp only [exor, Equiv.coe_fn_mk]
      simp only [mul_comm (p (pauliXor i k.succ)) (p i)]
      split_ifs with h12
      · have hpi : 0 < p i := by
          by_contra h; have h0 : p i = 0 := le_antisymm (not_lt.mp h) (hp_nn i)
          rw [h0, zero_mul] at h12; exact lt_irrefl 0 h12
        have hpj : 0 < p (pauliXor i k.succ) := by
          by_contra h; have h0 : p (pauliXor i k.succ) = 0 := le_antisymm (not_lt.mp h) (hp_nn _)
          rw [h0, mul_zero] at h12; exact lt_irrefl 0 h12
        have h1 : Real.log (s a / s b) + Real.log (p i / p (pauliXor i k.succ)) =
            Real.log ((p i * s a) / (p (pauliXor i k.succ) * s b)) := by
          rw [show (p i * s a) / (p (pauliXor i k.succ) * s b) =
            (s a / s b) * (p i / p (pauliXor i k.succ)) by ring,
            Real.log_mul (div_pos (hs_pos a) (hs_pos b)).ne' (div_pos hpi hpj).ne']
        have h2 : Real.log (s b / s a) + Real.log (p (pauliXor i k.succ) / p i) =
            Real.log ((p (pauliXor i k.succ) * s b) / (p i * s a)) := by
          rw [show (p (pauliXor i k.succ) * s b) / (p i * s a) =
            (s b / s a) * (p (pauliXor i k.succ) / p i) by ring,
            Real.log_mul (div_pos (hs_pos b) (hs_pos a)).ne' (div_pos hpj hpi).ne']
        rw [h1, h2]
        have heq1 := logDivDiff_eq_gFn (mul_pos hpj (hs_pos b)) (mul_pos hpi (hs_pos a))
        have heq2 := logDivDiff_eq_gFn (mul_pos hpi (hs_pos a)) (mul_pos hpj (hs_pos b))
        rw [logDivDiff_symm] at heq1
        have heq := heq1.symm.trans heq2
        have hne1 : p i * s a ≠ 0 := (mul_pos hpi (hs_pos a)).ne'
        have hne2 : p (pauliXor i k.succ) * s b ≠ 0 := (mul_pos hpj (hs_pos b)).ne'
        field_simp [hpi.ne', hpj.ne', (hs_pos a).ne', (hs_pos b).ne'] at heq ⊢
        linear_combination heq
      · simp
    have hfE_sym : fEnv p k.succ (Real.log (s a / s b)) / s a =
        fEnv p k.succ (Real.log (s b / s a)) / s b := by
      unfold fEnv
      rw [Finset.sum_div, Finset.sum_div]
      let exor : Fin 4 ≃ Fin 4 := ⟨fun i => pauliXor i k.succ, fun i => pauliXor i k.succ,
        fun i => by dsimp only; rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right],
        fun i => by dsimp only; rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right]⟩
      rw [← Equiv.sum_comp exor]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hxor2 : pauliXor (exor i) k.succ = i := by
        dsimp only [exor, Equiv.coe_fn_mk]
        rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right]
      simp only [hxor2]
      dsimp only [exor, Equiv.coe_fn_mk]
      simp only [mul_comm (p (pauliXor i k.succ)) (p i)]
      split_ifs with h12
      · have hpi : 0 < p i := by
          by_contra h; have h0 : p i = 0 := le_antisymm (not_lt.mp h) (hp_nn i)
          rw [h0, zero_mul] at h12; exact lt_irrefl 0 h12
        have hpj : 0 < p (pauliXor i k.succ) := by
          by_contra h; have h0 : p (pauliXor i k.succ) = 0 := le_antisymm (not_lt.mp h) (hp_nn _)
          rw [h0, mul_zero] at h12; exact lt_irrefl 0 h12
        have h1 : Real.log (s a / s b) + Real.log (p i / p (pauliXor i k.succ)) =
            Real.log ((p i * s a) / (p (pauliXor i k.succ) * s b)) := by
          rw [show (p i * s a) / (p (pauliXor i k.succ) * s b) =
            (s a / s b) * (p i / p (pauliXor i k.succ)) by ring,
            Real.log_mul (div_pos (hs_pos a) (hs_pos b)).ne' (div_pos hpi hpj).ne']
        have h2 : Real.log (s b / s a) + Real.log (p (pauliXor i k.succ) / p i) =
            Real.log ((p (pauliXor i k.succ) * s b) / (p i * s a)) := by
          rw [show (p (pauliXor i k.succ) * s b) / (p i * s a) =
            (s b / s a) * (p (pauliXor i k.succ) / p i) by ring,
            Real.log_mul (div_pos (hs_pos b) (hs_pos a)).ne' (div_pos hpj hpi).ne']
        rw [h1, h2]
        have heq1 := arithWeight_eq_fFn (mul_pos hpj (hs_pos b)) (mul_pos hpi (hs_pos a))
        have heq2 := arithWeight_eq_fFn (mul_pos hpi (hs_pos a)) (mul_pos hpj (hs_pos b))
        rw [add_comm (p (pauliXor i k.succ) * s b) (p i * s a)] at heq1
        have heq := heq1.symm.trans heq2
        field_simp [hpi.ne', hpj.ne', (hs_pos a).ne', (hs_pos b).ne'] at heq ⊢
        linear_combination heq
      · simp
    rw [hJ_sym]
    have h1 : gEnv p k.succ (Real.log (s a / s b)) / 2 / s a =
        gEnv p k.succ (Real.log (s b / s a)) / 2 / s b := by
      rw [div_right_comm, hgE_sym, div_right_comm]
    have h2 : fEnv p k.succ (Real.log (s a / s b)) / s a =
        fEnv p k.succ (Real.log (s b / s a)) / s b := hfE_sym
    have h3 : gFn (Real.log (s a / s b)) / 2 / s a = gFn (Real.log (s b / s a)) / 2 / s b := by
      rw [div_right_comm, hg_sym, div_right_comm]
    have h4 : fFn (Real.log (s a / s b)) / s a = fFn (Real.log (s b / s a)) / s b := hf_sym
    ring_nf at h1 h2 h3 h4 ⊢
    linear_combination
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) * h1 +
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) * (55 / 100) * h2 -
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) * ((1 - q ^ 2) * pauliMultiplier p k.succ ^ 2) * h3 +
      Complex.normSq (pauliModeBlock ρ.mat k.succ a b) * ((1 - q ^ 2) * pauliMultiplier p k.succ ^ 2) * (35 / 100) * h4
  -- Bound each mode k by w_k * d * exp(-1 - Ystar)
  have hmode_bound : ∀ k : Fin 3,
      ∑ a : Fin m, ∑ b : Fin m,
        (Complex.normSq (pauliModeBlock ρ.mat k.succ a b) / s b) *
          (gEnv p k.succ (Real.log (s b / s a)) / 2 +
            55 / 100 * fEnv p k.succ (Real.log (s b / s a)) -
            (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 *
              (gFn (Real.log (s b / s a)) / 2 - 35 / 100 * fFn (Real.log (s b / s a)))) ≤
        w k * d * Real.exp (-1 - Ystar) := by
    intro k
    let term : Fin m → Fin m → ℝ := fun a b =>
      (Complex.normSq (pauliModeBlock ρ.mat k.succ a b) / s b) *
        (gEnv p k.succ (Real.log (s b / s a)) / 2 +
          55 / 100 * fEnv p k.succ (Real.log (s b / s a)) -
          (1 - q ^ 2) * pauliMultiplier p k.succ ^ 2 *
            (gFn (Real.log (s b / s a)) / 2 - 35 / 100 * fFn (Real.log (s b / s a))))
    let ub : Fin m → Fin m → ℝ := fun a b =>
      s b * Real.exp (-Real.log (s b / s a)) *
        Complex.normSq (pauliContraction ρ.mat s k.succ a b) *
        (w k * d / 2 * max (Real.log (s b / s a) - Ystar) 0)
    have hpt : ∀ a b : Fin m, s a ≤ s b → term a b ≤ ub a b := by
      intro a b hab
      have hy : 0 ≤ Real.log (s b / s a) := Real.log_nonneg ((one_le_div (hs_pos a)).mpr hab)
      have h3 := three_regime_pointwise hq0 hq1 (hw_ge1 k) hd hy
        (hshift_g k _) (hshift_f k _) (fEnv_le_gEnv hp_nn k.succ _)
        (fEnv_le_two hp_nn hp_sum k.succ _) (hbk_lo k) (hbk_le1 k) (hbk_hi k)
      have hnorm : Complex.normSq (pauliModeBlock ρ.mat k.succ a b) / s b =
          s b * Real.exp (-Real.log (s b / s a)) *
            Complex.normSq (pauliContraction ρ.mat s k.succ a b) := by
        unfold pauliContraction
        simp only [Matrix.of_apply, Complex.normSq_div, Complex.normSq_ofReal,
          Real.mul_self_sqrt (mul_pos (hs_pos a) (hs_pos b)).le]
        rw [Real.exp_neg, Real.exp_log (div_pos (hs_pos b) (hs_pos a)), inv_div]
        field_simp [(hs_pos a).ne', (hs_pos b).ne']
      dsimp only [term, ub]
      rw [hnorm]
      have hfac_nn : 0 ≤ s b * Real.exp (-Real.log (s b / s a)) *
          Complex.normSq (pauliContraction ρ.mat s k.succ a b) := by
        exact mul_nonneg (mul_nonneg (hs_pos b).le (Real.exp_pos _).le) (Complex.normSq_nonneg _)
      exact mul_le_mul_of_nonneg_left (by linarith) hfac_nn
    have hub_nn : ∀ a b : Fin m, 0 ≤ ub a b := fun a b =>
      mul_nonneg (mul_nonneg (mul_nonneg (hs_pos b).le (Real.exp_pos _).le) (Complex.normSq_nonneg _))
        (mul_nonneg (div_nonneg (mul_nonneg (by linarith [hw_ge1 k]) hd.le) (by norm_num))
          (le_max_right _ _))
    -- Split ∑ a, ∑ b into (s a ≤ s b) and (s b < s a), map second by symmetry to s a ≤ s b!
    have hsplit : ∑ a : Fin m, ∑ b : Fin m, term a b ≤
        2 * ∑ b : Fin m, ∑ a : Fin m, if s a ≤ s b then ub a b else 0 := by
      have h1 : ∀ a b : Fin m, term a b ≤
          (if s a ≤ s b then ub a b else 0) + (if s b ≤ s a then ub b a else 0) := by
        intro a b
        rcases le_total (s a) (s b) with hab | hba
        · rw [if_pos hab]
          have h2 : 0 ≤ if s b ≤ s a then ub b a else 0 := by
            split_ifs; exact hub_nn b a; exact le_rfl
          linarith [hpt a b hab]
        · rw [if_pos hba]
          have hterm_eq : term a b = term b a := (hsym_term k a b).symm
          rw [hterm_eq]
          have h2 : 0 ≤ if s a ≤ s b then ub a b else 0 := by
            split_ifs; exact hub_nn a b; exact le_rfl
          linarith [hpt b a hba]
      calc ∑ a : Fin m, ∑ b : Fin m, term a b
          ≤ ∑ a : Fin m, ∑ b : Fin m,
              ((if s a ≤ s b then ub a b else 0) + (if s b ≤ s a then ub b a else 0)) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h1 a b
        _ = (∑ a : Fin m, ∑ b : Fin m, if s a ≤ s b then ub a b else 0) +
            (∑ a : Fin m, ∑ b : Fin m, if s b ≤ s a then ub b a else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = 2 * ∑ b : Fin m, ∑ a : Fin m, if s a ≤ s b then ub a b else 0 := by
            rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a b => if s a ≤ s b then ub a b else 0)]
            ring
    have hmode := mode_oriented_sum_le s hs_pos hs_sum (pauliContraction ρ.mat s k.succ)
      (fun l => pauliContraction_col_normSq_le_one ρ.posSemidef s hs_pos hmarg k.succ l)
      (w := w k) (d := d) (Ystar := Ystar)
      (by linarith [hw_ge1 k]) hd.le
      (fun a b => w k * d / 2 * max (Real.log (s b / s a) - Ystar) 0)
      (fun _ _ _ => le_rfl)
    calc ∑ a : Fin m, ∑ b : Fin m, term a b
        ≤ 2 * ∑ b : Fin m, ∑ a : Fin m, if s a ≤ s b then ub a b else 0 := hsplit
      _ ≤ 2 * ((w k * d / 2) * Real.exp (-1 - Ystar)) :=
          mul_le_mul_of_nonneg_left hmode (by norm_num)
      _ = w k * d * Real.exp (-1 - Ystar) := by ring
  calc localDivE p m ρ - (1 - q ^ 2) * localDivB p m ρ
      ≤ ∑ k : Fin 3, (w k * d * Real.exp (-1 - Ystar)) :=
        hcomb.trans (Finset.sum_le_sum fun k _ => hmode_bound k)
    _ = (∑ k : Fin 3, w k) * d * Real.exp (-1 - Ystar) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ 4 * d * Real.exp (-1 - Ystar) := by
        have hfac : 0 ≤ d * Real.exp (-1 - Ystar) := by positivity
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hw_sum hfac
    _ = theorem1U q d := rfl

end

end InfoTheory.PaperProofs.PauliHashingGap
