import InfoTheory.PaperProofs.PauliHashingGapSupport.QuantumBridge
import InfoTheory.PaperProofs.PauliHashingGapSupport.Sharpness

/-!
# Concrete Matrix-Level Bridge for Theorem 2 (`thm:sharp`)

Constructs the explicit separable two-qubit witness density matrix
`ρ_{k,t} = (1/2) ((I + P_k)/2 ⊗ |ψ_+⟩⟨ψ_+| + (I - P_k)/2 ⊗ |ψ_-⟩⟨ψ_-|)`
with `|ψ_±⟩ = (√(1-t), ±√t)ᵀ` (`0 < t < 1/2`, `k ∈ {1, 2, 3}`), proves:
- `witnessState` is a valid separable two-qubit `DensityMatrix (2 * 2)` (`witnessState_isSeparable`),
- its marginal on `R` is `diag(1 - t, t)` (`witnessState_partialTraceA`),
- its exact receiver-reference output `(N_p ⊗ id_R)(ρ_{k,t})` has eigenvalues
  `(1 - x)/2, x/2, (1 - x)/2, x/2` where `x(1 - x) = t(1 - t)(1 - λ_k^2)`, giving
  `D_B = h(t) - h(x)` (`witnessState_relEntropyB_eq`),
- its exact environment-reference output equals `M Mᴴ` for `M = witnessEnvFactor p k t`
  from `Sharpness.lean`, giving `D_E = H(p) + h(t) - H((1 - t)p + t p')`
  (`witnessState_relEntropyE_eq`),
- exact eq. (7) `D_E - D_B = h(x) + H(p) - H((1 - t)p + t p') ≥ t(1-t)z ln(1/t) - t D(p' ‖ p)`
  directly on the concrete separable two-qubit state (`witnessState_localGap_ge`),
- strict positivity `D_E - D_B > 0` for every fixed `0 < q < 1/2` in BB84 on a concrete separable
  two-qubit state (`bb84_concrete_separable_pos`), and
- Theorem 2 (`theorem2_concrete_bb84`, `theorem2_concrete_general`) for both the arbitrary-reference
  and separable qubit-reference local suprema, plus the `limsup` bound on `Q - R_hash`.
-/

open scoped BigOperators Matrix ComplexOrder Topology
open InfoTheory InfoTheory.Bridge Filter

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Explicit separable two-qubit witness density matrix -/

/-- Reference pure-state density matrix `|ψ_s⟩⟨ψ_s|` where `|ψ_s⟩ = (√(1-t), s √t)ᵀ` for `s = ±1`. -/
def witnessRefPure (t s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 - t : ℝ) : ℂ), ((s * Real.sqrt (t * (1 - t)) : ℝ) : ℂ);
     ((s * Real.sqrt (t * (1 - t)) : ℝ) : ℂ), (t : ℂ)]

/-- Pauli eigenprojector `(I + s P_k) / 2` for `k ∈ Fin 4`, `s = ±1`. -/
def pauliProj (k : Fin 4) (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • pauliMat k)

/-- Concrete two-qubit witness matrix
`ρ_{k,t} = (1/2) (pauliProj k 1 ⊗ witnessRefPure t 1 + pauliProj k (-1) ⊗ witnessRefPure t (-1))`. -/
def witnessMat (k : Fin 4) (t : ℝ) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (kronMat (pauliProj k 1) (witnessRefPure t 1) +
    kronMat (pauliProj k (-1)) (witnessRefPure t (-1)))

/-- Diagonal reference marginal `σ_t = diag(1 - t, t)`. -/
def witnessMarginal (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![((1 - t : ℝ) : ℂ), (t : ℂ)]

theorem witnessRefPure_posSemidef {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hs : s = 1 ∨ s = -1) :
    (witnessRefPure t s).PosSemidef := by
  let v : Fin 2 → ℂ := ![((Real.sqrt (1 - t) : ℝ) : ℂ), ((s * Real.sqrt t : ℝ) : ℂ)]
  have hEq : witnessRefPure t s = Matrix.vecMulVec v (star v) := by
    ext i j
    have hmul : Real.sqrt (1 - t) * Real.sqrt t = Real.sqrt (t * (1 - t)) := by
      rw [← Real.sqrt_mul (by linarith), mul_comm (1 - t) t]
    have hsq1 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt (by linarith)
    have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    fin_cases i <;> fin_cases j <;>
    · simp only [witnessRefPure, Matrix.vecMulVec_apply, Pi.star_apply, v,
        Matrix.of_apply, RCLike.star_def, Complex.conj_ofReal, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_cast
      first
      | exact hsq1.symm
      | (rw [← hmul]; ring)
      | (symm; calc s * Real.sqrt t * (s * Real.sqrt t) = (s * s) * (Real.sqrt t * Real.sqrt t) := by ring
          _ = t := by rw [hs2, hsq2, one_mul])
      | (calc s * Real.sqrt (t * (1 - t)) = s * (Real.sqrt (1 - t) * Real.sqrt t) := by rw [hmul]
          _ = Real.sqrt (1 - t) * (s * Real.sqrt t) := by ring)
      | (calc s * Real.sqrt (t * (1 - t)) = s * (Real.sqrt (1 - t) * Real.sqrt t) := by rw [hmul]
          _ = s * Real.sqrt t * Real.sqrt (1 - t) := by ring)
  rw [hEq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply]
    have hfac : ∑ i : Fin 2, star (x i) * ∑ j : Fin 2, v i * star (v j) * x j =
        (∑ i : Fin 2, star (x i) * v i) * star (∑ i : Fin 2, star (x i) * v i) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [star_mul]; ring
    rw [hfac, Complex.star_def, Complex.mul_conj]
    exact_mod_cast Complex.normSq_nonneg _

theorem witnessRefPure_trace (t s : ℝ) : (witnessRefPure t s).trace = 1 := by
  simp [witnessRefPure, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

theorem pauliProj_posSemidef (k : Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (pauliProj k s).PosSemidef := by
  have hH : (pauliProj k s).IsHermitian := by
    unfold pauliProj
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, (pauliMat_isHermitian k).eq]
  have hsq : pauliProj k s * pauliProj k s = pauliProj k s := by
    unfold pauliProj
    have hs2 : ((s : ℂ) * (s : ℂ)) = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hp2 : pauliMat k * pauliMat k = 1 := pauliMat_mul_self k
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • pauliMat k) *
        ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • pauliMat k) =
        (2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (s : ℂ) • pauliMat k) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        hs2, hp2, one_smul]
      ext i j; simp; ring
    rw [hprod, smul_smul]
    congr 1; norm_num
  have h1 := posSemidef_conj_hermitian hH (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))
  rwa [Matrix.mul_one, hsq] at h1

theorem pauliProj_trace (k : Fin 4) (hk : k ≠ 0) (s : ℝ) : (pauliProj k s).trace = 1 := by
  unfold pauliProj
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have htrP : (pauliMat k).trace = 0 := by
    fin_cases k
    · exact absurd rfl hk
    · simp [pauliMat, pauliX, Matrix.trace, Matrix.diag]
    · simp [pauliMat, pauliZ, Matrix.trace, Matrix.diag]
    · simp [pauliMat, pauliY, Matrix.trace, Matrix.diag]
  rw [htr1, htrP]; norm_num

/-- Kronecker product of two positive semidefinite matrices is positive semidefinite. -/
theorem kronMat_posSemidef {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (kronMat A B).PosSemidef := by
  -- Use spectral decomposition of A and B: A = U D_A Uᴴ, B = V D_B Vᴴ
  have hAH : A.IsHermitian := hA.1
  have hBH : B.IsHermitian := hB.1
  let U : Matrix (Fin m) (Fin m) ℂ := hAH.eigenvectorUnitary
  let V : Matrix (Fin n) (Fin n) ℂ := hBH.eigenvectorUnitary
  let DA : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun i => (hAH.eigenvalues i : ℂ))
  let DB : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j => (hBH.eigenvalues j : ℂ))
  have hA_eq : A = U * DA * Uᴴ := by
    simpa [U, DA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hAH.spectral_theorem
  have hB_eq : B = V * DB * Vᴴ := by
    simpa [V, DB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using hBH.spectral_theorem
  have hAB : kronMat A B = kronMat U V * kronMat DA DB * (kronMat U V)ᴴ := by
    rw [hA_eq, hB_eq, ← kronMat_mul, ← kronMat_mul, kronMat_conjTranspose]
  have hD_psd : (kronMat DA DB).PosSemidef := by
    have hD_diag : kronMat DA DB = Matrix.diagonal (fun x : Fin (m * n) =>
        if hm : n = 0 then 0 else
          ((hAH.eigenvalues ⟨x.1 / n, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ *
            hBH.eigenvalues ⟨x.1 % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hm)⟩ : ℝ) : ℂ)) := by
      ext i j
      by_cases hn : n = 0
      · subst hn; exact Fin.elim0 i
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      simp only [kronMat, DA, DB, Matrix.of_apply, Matrix.diagonal_apply, hn, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp [Complex.ofReal_mul]
      · simp only [hij, ↓reduceIte]
        by_cases hdiv : i.1 / n = j.1 / n
        · by_cases hmod : i.1 % n = j.1 % n
          · exfalso; apply hij; ext
            calc i.1 = n * (i.1 / n) + i.1 % n := (Nat.div_add_mod i.1 n).symm
              _ = n * (j.1 / n) + j.1 % n := by rw [hdiv, hmod]
              _ = j.1 := Nat.div_add_mod j.1 n
          · have hfin : (⟨i.1 % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ≠ ⟨j.1 % n, Nat.mod_lt _ hn_pos⟩ :=
              fun h => hmod (congrArg Fin.val h)
            simp [hfin]
        · have hfin : (⟨i.1 / n, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ : Fin m) ≠
              ⟨j.1 / n, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ :=
            fun h => hdiv (congrArg Fin.val h)
          simp [hfin]
    rw [hD_diag]
    rw [Matrix.posSemidef_diagonal_iff]
    intro x
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 x
    simp only [hn, ↓reduceDIte]
    exact_mod_cast mul_nonneg (hA.eigenvalues_nonneg _) (hB.eigenvalues_nonneg _)
  rw [hAB]
  exact Matrix.PosSemidef.mul_mul_conjTranspose_same hD_psd (kronMat U V)

theorem kronMat_trace {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (kronMat A B).trace = A.trace * B.trace := by
  by_cases hn : n = 0
  · subst hn; simp [Matrix.trace]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  simp only [Matrix.trace, Matrix.diag, kronMat, Matrix.of_apply, Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finProdFinEquiv.symm) _ _ fun x => ?_
  simp only [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat]

/-- Separability predicate for a bipartite `DensityMatrix (m * n)`: convex combination of
product density matrices. -/
def IsSeparable {m n : ℕ} (ρ : DensityMatrix (m * n)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℝ) (A : Fin k → DensityMatrix m) (B : Fin k → DensityMatrix n),
    (∀ i, 0 ≤ w i) ∧ (∑ i : Fin k, w i = 1) ∧
    ρ.mat = ∑ i : Fin k, (w i : ℂ) • kronMat (A i).mat (B i).mat

/-- The concrete two-qubit witness `DensityMatrix (2 * 2)` for `k ≠ 0` and `0 ≤ t ≤ 1`. -/
def witnessState (k : Fin 4) (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    DensityMatrix (2 * 2) where
  mat := witnessMat k t
  posSemidef := by
    unfold witnessMat
    have h1 := kronMat_posSemidef (pauliProj_posSemidef k (Or.inl rfl))
      (witnessRefPure_posSemidef ht0 ht1 (Or.inl rfl))
    have h2 := kronMat_posSemidef (pauliProj_posSemidef k (Or.inr rfl))
      (witnessRefPure_posSemidef ht0 ht1 (Or.inr rfl))
    have hadd := h1.add h2
    exact hadd.smul (show (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2))
  trace_one := by
    unfold witnessMat
    rw [Matrix.trace_smul, Matrix.trace_add, kronMat_trace, kronMat_trace,
      pauliProj_trace k hk 1, pauliProj_trace k hk (-1),
      witnessRefPure_trace t 1, witnessRefPure_trace t (-1)]
    norm_num

/-- `witnessState k hk ht0 ht1` is separable (convex combination of two product states). -/
theorem witnessState_isSeparable (k : Fin 4) (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsSeparable (witnessState k hk ht0 ht1) := by
  let A0 : DensityMatrix 2 := ⟨pauliProj k 1, pauliProj_posSemidef k (Or.inl rfl), pauliProj_trace k hk 1⟩
  let A1 : DensityMatrix 2 := ⟨pauliProj k (-1), pauliProj_posSemidef k (Or.inr rfl), pauliProj_trace k hk (-1)⟩
  let B0 : DensityMatrix 2 := ⟨witnessRefPure t 1, witnessRefPure_posSemidef ht0 ht1 (Or.inl rfl), witnessRefPure_trace t 1⟩
  let B1 : DensityMatrix 2 := ⟨witnessRefPure t (-1), witnessRefPure_posSemidef ht0 ht1 (Or.inr rfl), witnessRefPure_trace t (-1)⟩
  refine ⟨2, ![1 / 2, 1 / 2], ![A0, A1], ![B0, B1], ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp only [witnessState, witnessMat, A0, A1, B0, B1, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_add]

/-- Pauli expansion of `witnessMat`:
`ρ_{k,t} = (1/2) (I ⊗ diag(1 - t, t) + P_k ⊗ √(t(1-t)) X)`. -/
theorem witnessMat_pauli_expand (k : Fin 4) (t : ℝ) :
    witnessMat k t =
      ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
        kronMat (pauliMat k) (((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) • pauliX)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [witnessMat, pauliProj, witnessRefPure, witnessMarginal, kronMat, pauliX]
    try ring

/-- Reference marginal of `witnessMat k t` is `diag(1 - t, t)` for any `k ≠ 0`. -/
theorem witnessMat_partialTraceA (k : Fin 4) (hk : k ≠ 0) (t : ℝ) :
    partialTraceA (witnessMat k t) = witnessMarginal t := by
  rw [witnessMat_pauli_expand]
  have htrP : pauliMat k 0 0 + pauliMat k 1 1 = 0 := by
    fin_cases k
    · exact absurd rfl hk
    · simp [pauliMat, pauliX]
    · simp [pauliMat, pauliZ]
    · simp [pauliMat, pauliY]
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp [partialTraceA, kronMat, witnessMarginal, pauliX, Fin.sum_univ_two]
    try linear_combination ((1 / 2 : ℂ) * ((Real.sqrt (t * (1 - t)) : ℝ) : ℂ)) * htrP
    try ring

/-! ### Receiver-reference output `(N_p ⊗ id_R)(ρ_{k,t})` and exact `D_B = h(t) - h(x)` -/

/-- Extended Pauli channel `(N_p ⊗ id_m)(ρ) = ∑_i p_i (P_i ⊗ I_m) ρ (P_i ⊗ I_m)`. -/
def pauliExt (p : Fin 4 → ℝ) (m : ℕ) (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  ∑ i : Fin 4, (p i : ℂ) • (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
    kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ))

theorem pauliExt_kron (p : Fin 4 → ℝ) {m : ℕ}
    (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) :
    pauliExt p m (kronMat A B) = kronMat (pauliB p A) B := by
  unfold pauliExt pauliB
  have hterm : ∀ i : Fin 4,
      (p i : ℂ) • (kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) * kronMat A B *
        kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ)) =
      kronMat ((p i : ℂ) • (pauliMat i * A * pauliMat i)) B := fun i => by
    rw [kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, kronMat_smul_left]
  simp_rw [hterm]
  ext a b
  simp only [kronMat, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Receiver-reference output of `witnessMat k t` under `N_p ⊗ id_2`:
`(1/2) (I ⊗ diag(1 - t, t) + λ_k P_k ⊗ √(t(1-t)) X)`. -/
theorem pauliExt_witnessMat (p : Fin 4 → ℝ) (hp_sum : ∑ i : Fin 4, p i = 1)
    (k : Fin 4) (t : ℝ) :
    pauliExt p 2 (witnessMat k t) =
      ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
        kronMat (pauliMat k) (((pauliMultiplier p k * Real.sqrt (t * (1 - t)) : ℝ) : ℂ) • pauliX)) := by
  rw [witnessMat_pauli_expand]
  have hlin : ∀ (c : ℂ) (X Y : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ),
      pauliExt p 2 (c • (X + Y)) = c • (pauliExt p 2 X + pauliExt p 2 Y) := by
    intro c X Y
    unfold pauliExt
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add,
      Finset.sum_add_distrib, smul_comm _ c, ← Finset.smul_sum]
  rw [hlin, pauliExt_kron, pauliExt_kron]
  have hI : pauliB p (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have := pauliB_pauliMat hp_sum 0
    simpa [pauliMat, pauliI, pauliMultiplier] using this
  rw [hI, pauliB_pauliMat hp_sum k]
  congr 1; congr 1
  ext a b
  simp [kronMat, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- Diagonalizing unitary `U_k` for each nonidentity Pauli `P_k` (`k ∈ {1, 2, 3}`):
`U_k * diag(1, -1) * U_kᴴ = P_k` and `U_k * U_kᴴ = 1`. -/
private def pauliDiagUnitary (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  match k with
  | 0 => 1
  | 1 => !![s, s; s, -s]
  | 2 => 1
  | 3 => !![s, s; Complex.I * s, -Complex.I * s]

private theorem pauliDiagUnitary_unitary (k : Fin 4) :
    pauliDiagUnitary k * (pauliDiagUnitary k)ᴴ = 1 := by
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = (1 / 2 : ℂ) := by
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ)
    rw [← Complex.ofReal_pow]
    have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h]; norm_num
  have hstar_s : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_def : ((1 / Real.sqrt 2 : ℝ) : ℂ) = s := rfl
  fin_cases k
  · simp [pauliDiagUnitary]
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.one_apply, RCLike.star_def, map_neg, hstar_s,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      ring_nf; try rw [hs2]; try norm_num
  · simp [pauliDiagUnitary]
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.one_apply, RCLike.star_def, map_neg, map_mul, Complex.conj_I, hstar_s,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      ring_nf; try (rw [hs2]; norm_num); try (rw [hs2, Complex.I_sq]; norm_num)

private theorem pauliDiagUnitary_conj_mul (k : Fin 4) :
    (pauliDiagUnitary k)ᴴ * pauliDiagUnitary k = 1 := by
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = (1 / 2 : ℂ) := by
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ)
    rw [← Complex.ofReal_pow]
    have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h]; norm_num
  have hstar_s : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_def : ((1 / Real.sqrt 2 : ℝ) : ℂ) = s := rfl
  fin_cases k
  · simp [pauliDiagUnitary]
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, RCLike.star_def, map_neg, hstar_s,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      ring_nf; try rw [hs2]; try norm_num
  · simp [pauliDiagUnitary]
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply, RCLike.star_def, map_neg, map_mul, Complex.conj_I, hstar_s,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      ring_nf; try (rw [hs2]; norm_num); try (rw [hs2, Complex.I_sq]; norm_num)

private theorem pauliDiagUnitary_conj_Z (k : Fin 4) (hk : k ≠ 0) :
    pauliDiagUnitary k * pauliZ * (pauliDiagUnitary k)ᴴ = pauliMat k := by
  set s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs2 : s ^ 2 = (1 / 2 : ℂ) := by
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ)
    rw [← Complex.ofReal_pow]
    have h : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [h]; norm_num
  have hstar_s : starRingEnd ℂ s = s := Complex.conj_ofReal _
  have hs_def : ((1 / Real.sqrt 2 : ℝ) : ℂ) = s := rfl
  fin_cases k
  · exact absurd rfl hk
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, pauliZ, pauliMat, pauliX, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, RCLike.star_def, map_neg, hstar_s,
        Fin.zero_eta, Fin.mk_one]
      ring_nf; try rw [hs2]; try norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliDiagUnitary, pauliMat, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [pauliDiagUnitary, hs_def, pauliZ, pauliMat, pauliY, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, RCLike.star_def, map_neg,
        map_mul, Complex.conj_I, hstar_s, Fin.zero_eta, Fin.mk_one]
      ring_nf; try rw [hs2]; try ring

/-- Exact 2×2 orthogonal eigenvector matrix diagonalizing
`B(s) = (1/2) !![1 - t, s * α; s * α, t]` to `diag((1 - x)/2, x/2)` where
`α = λ √(t(1-t))`, `z = 1 - λ^2`, `x = witnessX t z`. -/
private def blockRot (t α x s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let d := Real.sqrt ((1 - t - x) ^ 2 + α ^ 2)
  let c : ℂ := (((1 - t - x) / d : ℝ) : ℂ)
  let u : ℂ := ((s * α / d : ℝ) : ℂ)
  !![c, -u; u, c]

private theorem blockRot_unitary {t α x s : ℝ} (htx : 0 < 1 - t - x) (hs : s = 1 ∨ s = -1) :
    blockRot t α x s * (blockRot t α x s)ᴴ = 1 := by
  set d := Real.sqrt ((1 - t - x) ^ 2 + α ^ 2)
  have hd_def : Real.sqrt ((1 - t - x) ^ 2 + α ^ 2) = d := rfl
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = (1 - t - x) ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  rcases hs with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [blockRot, hd_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.one_apply, RCLike.star_def, Complex.conj_ofReal, map_neg,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_cast
      try simp only [Int.cast_negSucc]
      field_simp [hd_ne]
      try rw [hd_sq]
      try ring

private theorem blockRot_conj_mul {t α x s : ℝ} (htx : 0 < 1 - t - x) (hs : s = 1 ∨ s = -1) :
    (blockRot t α x s)ᴴ * blockRot t α x s = 1 := by
  set d := Real.sqrt ((1 - t - x) ^ 2 + α ^ 2)
  have hd_def : Real.sqrt ((1 - t - x) ^ 2 + α ^ 2) = d := rfl
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = (1 - t - x) ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  rcases hs with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [blockRot, hd_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.one_apply, RCLike.star_def, Complex.conj_ofReal, map_neg,
        Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_cast
      try simp only [Int.cast_negSucc]
      field_simp [hd_ne]
      try rw [hd_sq]
      try ring

private theorem blockRot_diag {t α x s : ℝ} (htx : 0 < 1 - t - x) (hs : s = 1 ∨ s = -1)
    (hα : α ^ 2 = t * (1 - t) - x * (1 - x)) :
    blockRot t α x s * Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)] *
      (blockRot t α x s)ᴴ =
    ((1 / 2 : ℝ) : ℂ) • !![((1 - t : ℝ) : ℂ), ((s * α : ℝ) : ℂ);
      ((s * α : ℝ) : ℂ), (t : ℂ)] := by
  set d := Real.sqrt ((1 - t - x) ^ 2 + α ^ 2)
  have hd_def : Real.sqrt ((1 - t - x) ^ 2 + α ^ 2) = d := rfl
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd_sq : d ^ 2 = (1 - t - x) ^ 2 + α ^ 2 := Real.sq_sqrt (by positivity)
  have hd_ne : d ≠ 0 := hd_pos.ne'
  rcases hs with rfl | rfl <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [blockRot, hd_def, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.smul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.star_def, Complex.conj_ofReal, map_neg,
        smul_eq_mul, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_zero, add_zero, zero_add]
      norm_cast
      try simp only [Int.cast_negSucc]
      field_simp [hd_ne]
      rw [hd_sq]
      have hα' : α * α = t * (1 - t) - x * (1 - x) := by simpa [sq] using hα
      try rw [hα]
      try rw [hα']
      ring

private def blockDiag2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
  Matrix.of fun i j =>
    if i.1 / 2 = j.1 / 2 then
      if i.1 / 2 = 0 then A ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
      else B ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by omega)⟩
    else 0

private theorem blockDiag2_mul (A₁ B₁ A₂ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiag2 A₁ B₁ * blockDiag2 A₂ B₂ = blockDiag2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]

private theorem blockDiag2_conjTranspose (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (blockDiag2 A B)ᴴ = blockDiag2 Aᴴ Bᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, Matrix.conjTranspose_apply]

private theorem blockDiag2_one :
    blockDiag2 (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDiag2]

private theorem blockDiag2_eq_kronZ (t α : ℝ) :
    blockDiag2
      (((1 / 2 : ℝ) : ℂ) • !![((1 - t : ℝ) : ℂ), ((1 * α : ℝ) : ℂ); ((1 * α : ℝ) : ℂ), (t : ℂ)])
      (((1 / 2 : ℝ) : ℂ) • !![((1 - t : ℝ) : ℂ), (((-1) * α : ℝ) : ℂ); (((-1) * α : ℝ) : ℂ), (t : ℂ)]) =
    ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
      kronMat pauliZ (((α : ℝ) : ℂ) • pauliX)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [blockDiag2, kronMat, witnessMarginal, pauliZ, pauliX]

private theorem vnEntropyNat_blockDiag2_diag {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    vnEntropyNat (blockDiag2
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])) =
    Real.log 2 + binEntNat x := by
  let v : Fin (2 * 2) → ℝ := ![(1 - x) / 2, x / 2, (1 - x) / 2, x / 2]
  have hD_sum : ∑ i : Fin (2 * 2), v i = 1 := by
    change ∑ i : Fin 4, v i = 1
    simp [Fin.sum_univ_four, v]; ring
  have hD_eq : blockDiag2
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)]) =
      Matrix.diagonal (fun i : Fin (2 * 2) => (v i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2, v]
  rw [hD_eq, vnEntropyNat_diag v (fun i => by fin_cases i <;> dsimp [v] <;> linarith) hD_sum]
  change ∑ i : Fin 4, -(v i * Real.log (v i)) = Real.log 2 + binEntNat x
  simp only [Fin.sum_univ_four, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have h1x_pos : 0 < 1 - x := by linarith
  have hlog_1x : Real.log ((1 - x) / 2) = Real.log (1 - x) - Real.log 2 :=
    Real.log_div h1x_pos.ne' (by norm_num)
  by_cases hx_zero : x = 0
  · subst hx_zero; simp [binEntNat, hlog_1x]; ring
  · have hx_pos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
    have hlog_x : Real.log (x / 2) = Real.log x - Real.log 2 :=
      Real.log_div hx_pos.ne' (by norm_num)
    rw [hlog_1x, hlog_x]
    unfold binEntNat; ring

private theorem witnessReceiver_unitary_diag (k : Fin 4) (hk : k ≠ 0)
    {t α x : ℝ} (htx : 0 < 1 - t - x) (hα_sq : α ^ 2 = t * (1 - t) - x * (1 - x)) :
    ∃ U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ, Uᴴ * U = 1 ∧
      U * blockDiag2 (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])
            (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)]) * Uᴴ =
        ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
          kronMat (pauliMat k) (((α : ℝ) : ℂ) • pauliX)) := by
  let Rplus := blockRot t α x 1
  let Rminus := blockRot t α x (-1)
  let B : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := blockDiag2 Rplus Rminus
  let Uk : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := kronMat (pauliDiagUnitary k) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let U : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := Uk * B
  let D2 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)]
  let D : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := blockDiag2 D2 D2
  have hB_unit : Bᴴ * B = 1 := by
    simp only [B, Rplus, Rminus, blockDiag2_conjTranspose, blockDiag2_mul,
      blockRot_conj_mul (α := α) htx (Or.inl rfl),
      blockRot_conj_mul (α := α) htx (Or.inr rfl), blockDiag2_one]
  have hUk_unit : Ukᴴ * Uk = 1 := by
    simp only [Uk, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul,
      pauliDiagUnitary_conj_mul k, Matrix.mul_one, kronMat_one]
  have hU_unit : Uᴴ * U = 1 := by
    calc Uᴴ * U = Bᴴ * (Ukᴴ * Uk) * B := by simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUk_unit, Matrix.mul_one, hB_unit]
  have hBDB : B * D * Bᴴ =
      ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
        kronMat pauliZ (((α : ℝ) : ℂ) • pauliX)) := by
    have h1 : B * D * Bᴴ = blockDiag2 (Rplus * D2 * Rplusᴴ) (Rminus * D2 * Rminusᴴ) := by
      simp only [B, D, blockDiag2_conjTranspose, blockDiag2_mul]
    rw [h1, blockRot_diag htx (Or.inl rfl) hα_sq, blockRot_diag htx (Or.inr rfl) hα_sq]
    exact blockDiag2_eq_kronZ t α
  refine ⟨U, hU_unit, ?_⟩
  calc U * D * Uᴴ
      = Uk * (B * D * Bᴴ) * Ukᴴ := by simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Uk *
          (((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
            kronMat pauliZ (((α : ℝ) : ℂ) • pauliX))) *
          kronMat (pauliDiagUnitary k)ᴴ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [hBDB]; simp only [Uk, kronMat_conjTranspose, Matrix.conjTranspose_one]
    _ = ((1 / 2 : ℝ) : ℂ) • (kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (witnessMarginal t) +
          kronMat (pauliMat k) (((α : ℝ) : ℂ) • pauliX)) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
        apply congrArg (((1 / 2 : ℝ) : ℂ) • ·)
        simp only [Uk]
        rw [kronMat_mul, kronMat_mul, kronMat_mul, kronMat_mul,
          Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
          pauliDiagUnitary_unitary k, pauliDiagUnitary_conj_Z k hk]

/-- Exact von Neumann entropy of `(N_p ⊗ id_2)(ρ_{k,t})` equals `ln 2 + h(x)` where
`x = witnessX t (1 - λ_k^2)`. -/
theorem vnEntropyNat_pauliExt_witnessMat (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (k : Fin 4) (hk : k ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let z := 1 - pauliMultiplier p k ^ 2
    let x := witnessX t z
    vnEntropyNat (pauliExt p 2 (witnessMat k t)) = Real.log 2 + binEntNat x := by
  intro z x
  have hlam : |pauliMultiplier p k| ≤ 1 := by
    unfold pauliMultiplier
    split_ifs with hk0
    · norm_num
    · have hsum_ge : p 0 + p k ≤ ∑ i : Fin 4, p i := by
        rw [Fin.sum_univ_four]
        fin_cases k
        · exact absurd rfl hk0
        · dsimp; linarith [hp_nn 2, hp_nn 3]
        · dsimp; linarith [hp_nn 1, hp_nn 3]
        · dsimp; linarith [hp_nn 1, hp_nn 2]
      rw [abs_le]
      constructor <;> linarith [hp_nn 0, hp_nn k]
  have hz0 : 0 ≤ z := by
    have : pauliMultiplier p k ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (by rwa [abs_one] : |pauliMultiplier p k| ≤ |1|)
      simpa using this
    linarith
  have hz1 : z ≤ 1 := by linarith [sq_nonneg (pauliMultiplier p k)]
  obtain ⟨hx_ge, hx_le_t, hx_le_half⟩ := witnessX_bounds ht0.le ht1.le hz0 hz1
  have htx : 0 < 1 - t - x := by linarith
  have hdisc : 0 ≤ 1 - 4 * t * (1 - t) * z := by
    nlinarith [sq_nonneg (1 - 2 * t), mul_nonneg ht0.le (show 0 ≤ 1 - t by linarith)]
  have hx_eq : x * (1 - x) = t * (1 - t) * z := witnessX_mul_one_sub hdisc
  set α := pauliMultiplier p k * Real.sqrt (t * (1 - t))
  have hα_sq : α ^ 2 = t * (1 - t) - x * (1 - x) := by
    have hsqrt : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) :=
      Real.sq_sqrt (mul_nonneg ht0.le (by linarith))
    dsimp only [α, z] at hx_eq ⊢
    nlinarith [hsqrt]
  obtain ⟨U, hU_unit, hUDU⟩ := witnessReceiver_unitary_diag k hk htx hα_sq
  rw [pauliExt_witnessMat p hp_sum k t, ← hUDU]
  have hconj : vnEntropyNat (U * blockDiag2 (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)]) * Uᴴ) =
    vnEntropyNat (blockDiag2 (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])
      (Matrix.diagonal ![(((1 - x) / 2 : ℝ) : ℂ), ((x / 2 : ℝ) : ℂ)])) :=
    congrArg (Real.log 2 * ·) (matEntropy_unitary_conj U hU_unit _)
  rw [hconj]
  have hx0 : 0 ≤ x := le_trans (mul_nonneg (mul_nonneg ht0.le (by linarith)) hz0) hx_ge
  exact vnEntropyNat_blockDiag2_diag hx0 (by linarith)

/-- Exact receiver relative entropy `D_B = D((N_p ⊗ id_2)(ρ_{k,t}) ‖ π ⊗ σ_t) = h(t) - h(x)`. -/
theorem witnessState_relEntropyB_eq (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (k : Fin 4) (hk : k ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    let z := 1 - pauliMultiplier p k ^ 2
    let x := witnessX t z
    relEntropyNat (pauliExt p 2 (witnessMat k t))
      (kronMat (maxMixedN 1).mat (witnessMarginal t)) = binEntNat t - binEntNat x := by
  intro z x
  let w : Fin (2 * 2) → ℝ := ![(1 - t) / 2, t / 2, (1 - t) / 2, t / 2]
  have hw_pos : ∀ i, 0 < w i := fun i => by fin_cases i <;> dsimp [w] <;> linarith
  have htarget : kronMat (maxMixedN 1).mat (witnessMarginal t) =
      Matrix.diagonal (fun i => (w i : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kronMat, maxMixedN, witnessMarginal, w, Matrix.diagonal_apply] <;> ring
  rw [htarget, relEntropyNat_diagonal_target _ w hw_pos,
    vnEntropyNat_pauliExt_witnessMat p hp_nn hp_sum k hk ht0 ht1]
  have hdiag : ∀ i : Fin (2 * 2), (pauliExt p 2 (witnessMat k t) i i).re = w i := by
    rw [pauliExt_witnessMat p hp_sum k t]
    intro i; fin_cases i <;>
      simp [kronMat, witnessMarginal, pauliX, w, Matrix.diagonal_apply] <;> ring
  simp_rw [hdiag]
  have hsum4 : ∑ i : Fin (2 * 2), w i * Real.log (w i) =
      ((1 - t) / 2) * Real.log ((1 - t) / 2) + (t / 2) * Real.log (t / 2) +
      ((1 - t) / 2) * Real.log ((1 - t) / 2) + (t / 2) * Real.log (t / 2) := by
    change ∑ i : Fin 4, w i * Real.log (w i) = _
    simp [Fin.sum_univ_four, w]
  rw [hsum4]
  have hlog1 : Real.log ((1 - t) / 2) = Real.log (1 - t) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog2 : Real.log (t / 2) = Real.log t - Real.log 2 :=
    Real.log_div ht0.ne' (by norm_num)
  rw [hlog1, hlog2]
  unfold binEntNat; ring

/-! ### Environment-reference output and exact `D_E = H(p) + h(t) - H((1-t)p + t p')` -/

private theorem pauliPhasePerm_isHermitian (k : Fin 4) :
    (pauliPhasePerm k)ᴴ = pauliPhasePerm k := by
  ext a b
  have htr : (pauliMat a * pauliMat b * pauliMat k)ᴴ = pauliMat k * pauliMat b * pauliMat a := by
    simp [Matrix.conjTranspose_mul, (pauliMat_isHermitian _).eq, Matrix.mul_assoc]
  have hcyc : (pauliMat k * pauliMat b * pauliMat a).trace =
      (pauliMat b * pauliMat a * pauliMat k).trace := by
    calc (pauliMat k * pauliMat b * pauliMat a).trace
        = (pauliMat k * (pauliMat b * pauliMat a)).trace := by rw [Matrix.mul_assoc]
      _ = (pauliMat b * pauliMat a * pauliMat k).trace := Matrix.trace_mul_comm _ _
  simp only [Matrix.conjTranspose_apply, pauliPhasePerm, Matrix.of_apply, star_mul,
    RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, htr, hcyc]
  ring

private theorem pauliPhasePerm_mul_conjTranspose (k : Fin 4) :
    pauliPhasePerm k * (pauliPhasePerm k)ᴴ = 1 := by
  have hU_isH : (pauliPhasePerm k)ᴴ = pauliPhasePerm k := pauliPhasePerm_isHermitian k
  have hU1 : (pauliPhasePerm k)ᴴ * pauliPhasePerm k = 1 := by
    have hU := pauliPhasePerm_conjTranspose_mul_diag k (fun _ => (1 : ℝ))
    have hdiag1 : Matrix.diagonal (fun _ : Fin 4 => ((1 : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp
      · simp [h]
    rwa [hdiag1, Matrix.mul_one] at hU
  calc pauliPhasePerm k * (pauliPhasePerm k)ᴴ
      = (pauliPhasePerm k)ᴴ * pauliPhasePerm k := by rw [hU_isH]
    _ = 1 := hU1

/-- Exact environment-reference output `(N_p^c ⊗ id_2)(ρ_{k,t})` on `Fin 8 = Fin 2 × Fin 4`
(reference index `r ∈ Fin 2`, environment error index `i ∈ Fin 4`), equal to `M Mᴴ` for
`M = witnessEnvFactor p k t` from `Sharpness.lean`. -/
def witnessEnvOut (p : Fin 4 → ℝ) (k : Fin 4) (t : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  witnessEnvFactor p k t * (witnessEnvFactor p k t)ᴴ

/-- Verification that `witnessEnvOut p k t` matches the exact complementary-channel action
`(N_p^c ⊗ id_2)(ρ_{k,t})`: its `((r, i), (r', j))` entry is
`√(p_i p_j) Tr_A[(P_j P_i ⊗ I_2) ρ_{k,t}]_{r, r'}`. -/
theorem witnessEnvOut_eq_compChannel (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (k : Fin 4) (hk : k ≠ 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ (r r' : Fin 2) (i j : Fin 4),
      let idx : Fin 8 := ⟨r.1 * 4 + i.1, by omega⟩
      let idx' : Fin 8 := ⟨r'.1 * 4 + j.1, by omega⟩
      witnessEnvOut p k t idx idx' =
        ((Real.sqrt (p i * p j) : ℝ) : ℂ) *
          ∑ a : Fin 2, ∑ b : Fin 2,
            (pauliMat j * pauliMat i) a b *
              witnessMat k t ⟨b.1 * 2 + r.1, by omega⟩ ⟨a.1 * 2 + r'.1, by omega⟩ := by
  intro r r' i j
  have htr_id : ∀ (i j : Fin 4), (pauliMat j * pauliMat i).trace = if i = j then 2 else 0 := by
    intro a b
    have h := pauliMat_trace_mul b a
    by_cases hab : a = b
    · subst hab; simpa using h
    · have hba : b ≠ a := Ne.symm hab
      simpa [hab, hba] using h
  have hU_herm : ∀ (i j : Fin 4), star (pauliPhasePerm k j i) = pauliPhasePerm k i j := fun a b =>
    congrFun (congrFun (pauliPhasePerm_isHermitian k) a) b
  have hU_mul : ∀ (i j : Fin 4),
      ∑ c : Fin 4, pauliPhasePerm k i c * star (pauliPhasePerm k j c) =
        if i = j then 1 else 0 := fun a b => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun (pauliPhasePerm_mul_conjTranspose k) a) b
  -- Compute LHS = (M * Mᴴ) idx idx' directly by cases on r, r' ∈ Fin 2
  have htr_rhs : ∑ a : Fin 2, ∑ b : Fin 2,
      (pauliMat j * pauliMat i) a b *
        witnessMat k t ⟨b.1 * 2 + r.1, by omega⟩ ⟨a.1 * 2 + r'.1, by omega⟩ =
      ((1 / 2 : ℝ) : ℂ) * ((pauliMat j * pauliMat i).trace * witnessMarginal t r r' +
        (pauliMat j * pauliMat i * pauliMat k).trace *
          (((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * pauliX r r')) := by
    rw [witnessMat_pauli_expand]
    have h1 : ∀ a b : Fin 2,
        witnessMat k t ⟨b.1 * 2 + r.1, by omega⟩ ⟨a.1 * 2 + r'.1, by omega⟩ =
        ((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) b a * witnessMarginal t r r' +
          pauliMat k b a * (((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * pauliX r r')) := by
      intro a b
      rw [witnessMat_pauli_expand]
      fin_cases a <;> fin_cases b <;> fin_cases r <;> fin_cases r' <;>
        simp [kronMat, Matrix.of_apply, smul_eq_mul, witnessMarginal]
    simp_rw [← witnessMat_pauli_expand, h1]
    have hsum_tr1 : ∑ a : Fin 2, ∑ b : Fin 2,
        (pauliMat j * pauliMat i) a b * (1 : Matrix (Fin 2) (Fin 2) ℂ) b a =
        (pauliMat j * pauliMat i).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_two]
    have hsum_tr2 : ∑ a : Fin 2, ∑ b : Fin 2,
        (pauliMat j * pauliMat i) a b * pauliMat k b a =
        (pauliMat j * pauliMat i * pauliMat k).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    calc ∑ a : Fin 2, ∑ b : Fin 2,
          (pauliMat j * pauliMat i) a b *
            (((1 / 2 : ℝ) : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) b a * witnessMarginal t r r' +
              pauliMat k b a * (((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * pauliX r r')))
        = ((1 / 2 : ℝ) : ℂ) *
            ((∑ a : Fin 2, ∑ b : Fin 2, (pauliMat j * pauliMat i) a b * (1 : Matrix (Fin 2) (Fin 2) ℂ) b a) *
              witnessMarginal t r r' +
            (∑ a : Fin 2, ∑ b : Fin 2, (pauliMat j * pauliMat i) a b * pauliMat k b a) *
              (((Real.sqrt (t * (1 - t)) : ℝ) : ℂ) * pauliX r r')) := by
          simp_rw [Fin.sum_univ_two]; ring
      _ = _ := by rw [hsum_tr1, hsum_tr2]
  rw [htr_rhs, htr_id i j]
  unfold witnessEnvOut
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessEnvFactor, Matrix.of_apply]
  have hsqrt_p : Real.sqrt (p i) * Real.sqrt (p j) = Real.sqrt (p i * p j) :=
    (Real.sqrt_mul (hp_nn i) (p j)).symm
  have hsqrt_t : Real.sqrt (1 - t) * Real.sqrt t = Real.sqrt (t * (1 - t)) := by
    rw [← Real.sqrt_mul (by linarith), mul_comm (1 - t) t]
  fin_cases r <;> fin_cases r'
  · -- r = 0, r' = 0
    simp only [Fin.val_zero, zero_mul, zero_add, i.2, j.2, ↓reduceDIte,
      witnessMarginal, pauliX, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, RCLike.star_def, Complex.conj_ofReal, mul_one]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (by linarith) (hp_nn i)),
          Real.sqrt_mul_self (hp_nn i)]
        push_cast; ring
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    · intro c _ hci; simp [Ne.symm hci]
    · intro h; exact absurd (Finset.mem_univ i) h
  · -- r = 0, r' = 1
    simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, i.2,
      show ¬(4 + j.1 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
      witnessMarginal, pauliX, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_zero, zero_add, mul_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, star_mul, RCLike.star_def, Complex.conj_ofReal, Fin.eta]
      rw [← Complex.star_def, hU_herm i j]
      simp only [pauliPhasePerm, Matrix.of_apply]
      have hsq : Real.sqrt ((1 - t) * p i) * Real.sqrt (t * p j) =
          Real.sqrt (p i * p j) * Real.sqrt (t * (1 - t)) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_mul ht0]
        calc Real.sqrt (1 - t) * Real.sqrt (p i) * (Real.sqrt t * Real.sqrt (p j))
            = (Real.sqrt (p i) * Real.sqrt (p j)) * (Real.sqrt (1 - t) * Real.sqrt t) := by ring
          _ = Real.sqrt (p i * p j) * Real.sqrt (t * (1 - t)) := by rw [hsqrt_p, hsqrt_t]
      calc (((Real.sqrt ((1 - t) * p i) : ℝ) : ℂ)) *
            ((((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i * pauliMat k).trace) *
              (((Real.sqrt (t * p j) : ℝ) : ℂ)))
          = (((Real.sqrt ((1 - t) * p i) * Real.sqrt (t * p j) : ℝ) : ℂ)) *
              (((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i * pauliMat k).trace) := by
            push_cast; ring
        _ = _ := by rw [hsq]; push_cast; ring
    · intro c _ hci; simp [Ne.symm hci]
    · intro h; exact absurd (Finset.mem_univ i) h
  · -- r = 1, r' = 0
    simp only [Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add, j.2,
      show ¬(4 + i.1 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
      witnessMarginal, pauliX, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq, mul_zero, zero_add, mul_one]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, mul_one, RCLike.star_def, Complex.conj_ofReal]
      simp only [pauliPhasePerm, Matrix.of_apply]
      have hsq : Real.sqrt (t * p i) * Real.sqrt ((1 - t) * p j) =
          Real.sqrt (p i * p j) * Real.sqrt (t * (1 - t)) := by
        rw [Real.sqrt_mul ht0, Real.sqrt_mul (by linarith)]
        calc Real.sqrt t * Real.sqrt (p i) * (Real.sqrt (1 - t) * Real.sqrt (p j))
            = (Real.sqrt (p i) * Real.sqrt (p j)) * (Real.sqrt (1 - t) * Real.sqrt t) := by ring
          _ = Real.sqrt (p i * p j) * Real.sqrt (t * (1 - t)) := by rw [hsqrt_p, hsqrt_t]
      calc (((Real.sqrt (t * p i) : ℝ) : ℂ) *
            (((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i * pauliMat k).trace)) *
            (((Real.sqrt ((1 - t) * p j) : ℝ) : ℂ))
          = (((Real.sqrt (t * p i) * Real.sqrt ((1 - t) * p j) : ℝ) : ℂ)) *
              (((1 / 2 : ℝ) : ℂ) * (pauliMat j * pauliMat i * pauliMat k).trace) := by
            push_cast; ring
        _ = _ := by rw [hsq]; push_cast; ring
    · intro c _ hcj; simp [Ne.symm hcj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · -- r = 1, r' = 1
    simp only [Fin.val_one, one_mul, show ¬(4 + i.1 < 4) by omega,
      show ¬(4 + j.1 < 4) by omega, ↓reduceDIte, Nat.add_sub_cancel_left,
      witnessMarginal, pauliX, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero]
    have hfac : ∑ c : Fin 4,
        (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c) *
          star (((Real.sqrt (t * p j) : ℝ) : ℂ) * pauliPhasePerm k j c) =
        (((Real.sqrt (t * p i) * Real.sqrt (t * p j) : ℝ) : ℂ)) *
          ∑ c : Fin 4, pauliPhasePerm k i c * star (pauliPhasePerm k j c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [hfac, hU_mul i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      rw [Real.mul_self_sqrt (mul_nonneg ht0 (hp_nn i)), Real.sqrt_mul_self (hp_nn i)]
      push_cast; ring
    · simp [hij]

/-- Exact environment relative entropy
`D_E = D(witnessEnvOut p k t ‖ σ_t ⊗ diag(p)) = H(p) + h(t) - H((1-t)p + t p')`. -/
theorem witnessState_relEntropyE_eq (p : Fin 4 → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (k : Fin 4) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2) :
    relEntropyNat (witnessEnvOut p k t)
      (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ)))) =
      shannonEntNat p + binEntNat t -
        shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k)) := by
  have hp_nn : ∀ i, 0 ≤ p i := fun i => (hp_pos i).le
  let w : Fin 8 → ℝ := fun idx =>
    if h : idx.1 < 4 then (1 - t) * p ⟨idx.1, h⟩ else t * p ⟨idx.1 - 4, by omega⟩
  have hw_pos : ∀ idx, 0 < w idx := fun idx => by
    dsimp [w]; split_ifs
    · exact mul_pos (by linarith) (hp_pos _)
    · exact mul_pos ht0 (hp_pos _)
  have htarget : kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ))) =
      Matrix.diagonal (fun idx => (w idx : ℂ)) := by
    ext a b
    by_cases hab : a = b
    · subst hab
      fin_cases a <;>
        simp [kronMat, witnessMarginal, w, Matrix.diagonal_apply, Complex.ofReal_mul]
    · simp only [kronMat, witnessMarginal, Matrix.of_apply, Matrix.diagonal_apply, hab, ↓reduceIte]
      by_cases hd : a.1 / 4 = b.1 / 4
      · have hm : a.1 % 4 ≠ b.1 % 4 := by
          intro h; apply hab; ext; omega
        have hfin : (⟨a.1 % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) ≠
            ⟨b.1 % 4, Nat.mod_lt _ (by omega)⟩ := fun h => hm (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨a.1 / 4, Nat.div_lt_of_lt_mul (by linarith [a.2])⟩ : Fin 2) ≠
            ⟨b.1 / 4, Nat.div_lt_of_lt_mul (by linarith [b.2])⟩ := fun h => hd (congrArg Fin.val h)
        simp [hfin]
  have hS_env : vnEntropyNat (witnessEnvOut p k t) =
      shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k)) := by
    unfold witnessEnvOut
    have hmix_sum : ∑ i : Fin 4, ((1 - t) * p i + t * p (pauliXor i k)) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
      have hp'_sum : ∑ i : Fin 4, p (pauliXor i k) = 1 := by
        have := Fintype.sum_equiv
          { toFun := fun i => pauliXor i k
            invFun := fun i => pauliXor i k
            left_inv := fun i => by fin_cases i <;> fin_cases k <;> decide
            right_inv := fun i => by fin_cases i <;> fin_cases k <;> decide }
          (fun i => p (pauliXor i k)) p (fun _ => rfl)
        rw [this, hp_sum]
      rw [hp'_sum]; ring
    rw [vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul,
      witnessEnvFactor_gram_eq_diag p hp_nn k ht0.le (by linarith),
      vnEntropyNat_diag _ (fun i => add_nonneg (mul_nonneg (by linarith) (hp_nn i))
        (mul_nonneg ht0.le (hp_nn _))) hmix_sum]
  rw [htarget, relEntropyNat_diagonal_target _ w hw_pos, hS_env]
  -- Compute diagonal entries of witnessEnvOut p k t: they equal w idx!
  have hdiag : ∀ idx : Fin 8, (witnessEnvOut p k t idx idx).re = w idx := by
    intro idx
    unfold witnessEnvOut
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, witnessEnvFactor, Matrix.of_apply]
    by_cases h4 : idx.1 < 4
    · simp only [h4, ↓reduceDIte, w]
      let i : Fin 4 := ⟨idx.1, h4⟩
      rw [Finset.sum_eq_single i]
      · simp only [i, ↓reduceIte, mul_one, RCLike.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_nonneg (by linarith) (hp_nn ⟨idx.1, h4⟩)),
          Complex.ofReal_re]
      · intro c _ hci; simp [i, Ne.symm hci]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [h4, ↓reduceDIte, w]
      let i : Fin 4 := ⟨idx.1 - 4, by omega⟩
      have hU1 : ∑ c : Fin 4, pauliPhasePerm k i c * star (pauliPhasePerm k i c) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using
          congrFun (congrFun (pauliPhasePerm_mul_conjTranspose k) i) i
      have hfac : ∑ c : Fin 4,
          (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c) *
            star (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c) =
          (((t * p i : ℝ) : ℂ)) * ∑ c : Fin 4, pauliPhasePerm k i c * star (pauliPhasePerm k i c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [star_mul, RCLike.star_def, Complex.conj_ofReal]
        calc ((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c *
              ((starRingEnd ℂ) (pauliPhasePerm k i c) * ((Real.sqrt (t * p i) : ℝ) : ℂ))
            = (((Real.sqrt (t * p i) * Real.sqrt (t * p i) : ℝ) : ℂ)) *
                (pauliPhasePerm k i c * star (pauliPhasePerm k i c)) := by
              rw [Complex.star_def]; push_cast; ring
          _ = ((t * p i : ℝ) : ℂ) * (pauliPhasePerm k i c * star (pauliPhasePerm k i c)) := by
              rw [Real.mul_self_sqrt (mul_nonneg ht0.le (hp_nn i))]
      change (∑ c : Fin 4, (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c) *
            star (((Real.sqrt (t * p i) : ℝ) : ℂ) * pauliPhasePerm k i c)).re = t * p i
      rw [hfac, hU1, mul_one, Complex.ofReal_re]
  simp_rw [hdiag]
  -- Evaluate -∑ idx : Fin 8, w idx * ln (w idx) = H(p) + h(t)
  have hsum_w : -(∑ idx : Fin 8, w idx * Real.log (w idx)) = shannonEntNat p + binEntNat t := by
    have hsplit : ∑ idx : Fin 8, w idx * Real.log (w idx) =
        ∑ i : Fin 4, ((1 - t) * p i) * Real.log ((1 - t) * p i) +
        ∑ i : Fin 4, (t * p i) * Real.log (t * p i) := by
      rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [w]
      norm_num
      ring
    rw [hsplit]
    have h1 : ∑ i : Fin 4, ((1 - t) * p i) * Real.log ((1 - t) * p i) =
        (1 - t) * Real.log (1 - t) - (1 - t) * shannonEntNat p := by
      have ht : ∀ i : Fin 4, ((1 - t) * p i) * Real.log ((1 - t) * p i) =
          ((1 - t) * Real.log (1 - t)) * p i + (1 - t) * (p i * Real.log (p i)) := fun i => by
        rw [Real.log_mul (by linarith) (hp_pos i).ne']; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      unfold shannonEntNat
      simp only [Finset.sum_neg_distrib]; ring
    have h2 : ∑ i : Fin 4, (t * p i) * Real.log (t * p i) =
        t * Real.log t - t * shannonEntNat p := by
      have ht : ∀ i : Fin 4, (t * p i) * Real.log (t * p i) =
          (t * Real.log t) * p i + t * (p i * Real.log (p i)) := fun i => by
        rw [Real.log_mul ht0.ne' (hp_pos i).ne']; ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum, mul_one]
      unfold shannonEntNat
      simp only [Finset.sum_neg_distrib]; ring
    rw [h1, h2]
    unfold binEntNat; ring
  linarith

/-- **Exact eq. (7) on the concrete separable two-qubit witness `witnessState`**:
`D_E - D_B = h(x) + H(p) - H((1 - t)p + t p') ≥ t(1 - t)(1 - λ_k^2) ln(1/t) - t D(p' ‖ p)`. -/
theorem witnessState_localGap_ge (p : Fin 4 → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (k : Fin 4) (hk : k ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hlam_lt : |pauliMultiplier p k| < 1) :
    let D_E := relEntropyNat (witnessEnvOut p k t)
      (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (p i : ℂ))))
    let D_B := relEntropyNat (pauliExt p 2 (witnessMat k t))
      (kronMat (maxMixedN 1).mat (witnessMarginal t))
    let z := 1 - pauliMultiplier p k ^ 2
    t * (1 - t) * z * Real.log (1 / t) - t * klDivNat (fun i => p (pauliXor i k)) p ≤
      D_E - D_B := by
  intro D_E D_B z
  dsimp only [D_E, D_B]
  have hp_nn : ∀ i, 0 ≤ p i := fun i => (hp_pos i).le
  rw [witnessState_relEntropyE_eq p hp_pos hp_sum k ht0 ht1,
    witnessState_relEntropyB_eq p hp_nn hp_sum k hk ht0 ht1]
  have hdiff : shannonEntNat p + binEntNat t -
      shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k)) -
      (binEntNat t - binEntNat (witnessX t z)) =
      binEntNat (witnessX t z) + shannonEntNat p -
        shannonEntNat (fun i => (1 - t) * p i + t * p (pauliXor i k)) := by ring
  rw [hdiff]
  have hz0 : 0 < z := by
    have hsq : pauliMultiplier p k ^ 2 < 1 := by
      have := sq_lt_sq.mpr (by rwa [abs_one] : |pauliMultiplier p k| < |1|)
      simpa using this
    linarith
  have hz1 : z ≤ 1 := by linarith [sq_nonneg (pauliMultiplier p k)]
  have h1 := binEntNat_witnessX_ge ht0 ht1 hz0 hz1
  have h2 := shannonEntNat_mix_le_tangent hp_pos hp_sum k ht0.le (by linarith)
  linarith

/-- **Strict positivity of `D_E - D_B > 0` for every fixed `0 < q < 1/2` in BB84** on the concrete
separable two-qubit density matrix `witnessState 1 (by decide) ht0 ht1`. -/
theorem bb84_concrete_separable_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    ∃ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2),
      IsSeparable (witnessState 1 (by decide) ht0.le (by linarith)) ∧
      0 < relEntropyNat (witnessEnvOut (bb84Law q) 1 t)
            (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (bb84Law q i : ℂ)))) -
          relEntropyNat (pauliExt (bb84Law q) 2 (witnessMat 1 t))
            (kronMat (maxMixedN 1).mat (witnessMarginal t)) := by
  have hp_pos : ∀ i, 0 < bb84Law q i := bb84Law_pos hq0 (by linarith)
  have hp_sum : ∑ i : Fin 4, bb84Law q i = 1 := bb84Law_sum q
  have hlam : pauliMultiplier (bb84Law q) 1 = 1 - 2 * q := by
    rw [pauliMultiplier_bb84]; simp [pauliWeight]
  have hlam_lt : |pauliMultiplier (bb84Law q) 1| < 1 := by
    rw [hlam, abs_lt]; constructor <;> linarith
  have hz : 1 - pauliMultiplier (bb84Law q) 1 ^ 2 = 4 * q * (1 - q) := by
    rw [hlam]; ring
  set D' := klDivNat (fun i => bb84Law q (pauliXor i 1)) (bb84Law q)
  have hz_pos : 0 < 4 * q * (1 - q) := mul_pos (mul_pos (by norm_num) hq0) (by linarith)
  let M := max (Real.log 2 + 1) (2 * (|D'| + 1) / (4 * q * (1 - q)))
  let t := Real.exp (-M)
  have ht0 : 0 < t := Real.exp_pos (-M)
  have hM_gt : Real.log 2 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht1 : t < 1 / 2 := by
    change Real.exp (-M) < 1 / 2
    rw [Real.exp_neg, one_div, inv_lt_inv₀ (Real.exp_pos M) (by norm_num)]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ < Real.exp M := Real.exp_lt_exp.mpr hM_gt
  refine ⟨t, ht0, ht1, witnessState_isSeparable 1 (by decide) ht0.le (by linarith), ?_⟩
  have hobs := witnessState_localGap_ge (bb84Law q) hp_pos hp_sum 1 (by decide) ht0 ht1 hlam_lt
  rw [hz] at hobs
  have hlogt : Real.log (1 / t) = M := by
    change Real.log (1 / Real.exp (-M)) = M
    rw [one_div, Real.exp_neg, inv_inv, Real.log_exp]
  rw [hlogt] at hobs
  have hMz : 2 * (|D'| + 1) ≤ M * (4 * q * (1 - q)) :=
    (div_le_iff₀ hz_pos).mp (le_max_right _ _)
  have hD_le : D' ≤ |D'| := le_abs_self D'
  have hpos : 0 < t * (1 - t) * (4 * q * (1 - q)) * M - t * D' := by
    have : t * (1 - t) * (4 * q * (1 - q)) * M - t * D' =
        t * ((1 - t) * (M * (4 * q * (1 - q))) - D') := by ring
    rw [this]
    have h1t : 1 / 2 < 1 - t := by linarith
    have hM_nn : 0 ≤ M * (4 * q * (1 - q)) := by linarith [abs_nonneg D']
    exact mul_pos ht0 (by nlinarith)
  linarith

/-! ### Theorem 2: concrete `limsup` bound on `Q - R_hash` -/

/-- **Theorem 2** (`thm:sharp`, second display): if `0 < (ln 2) Q(N_q) - R_hash(p_q) ≤ U(q, 4cq + q^2)`
eventually as `q ↓ 0`, then `limsup_{q ↓ 0} q ln((ln 2) Q(N_q) - R_hash(p_q)) / ln(1/q) ≤ -1/(4c)`. -/
theorem theorem2_capacity_limsup {c : ℝ} (hc : 0 < c) (gap : ℝ → ℝ)
    (hupper : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), gap q ≤ theorem1U q (4 * c * q + q ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      0 < gap q → q * Real.log (gap q) / Real.log (1 / q) ≤ -(1 / (4 * c)) + ε := by
  have hup_lim := theorem1U_scaled_log_tendsto hc
  have hup_ev := (Metric.tendsto_nhds.mp hup_lim) ε hε
  have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv_top
  filter_upwards [self_mem_nhdsWithin, hupper, hup_ev, hlog_top.eventually_gt_atTop 1]
    with q hq hup hup_e hlog1 hgap_pos
  have hq0 : 0 < q := Set.mem_Ioi.mp hq
  have hlog_pos : 0 < Real.log (1 / q) := by linarith
  have hlog_le : Real.log (gap q) ≤ Real.log (theorem1U q (4 * c * q + q ^ 2)) :=
    Real.log_le_log hgap_pos hup
  have hscale : q * Real.log (gap q) / Real.log (1 / q) ≤
      q * Real.log (theorem1U q (4 * c * q + q ^ 2)) / Real.log (1 / q) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hq0.le) hlog_pos.le
  rw [Real.dist_eq, abs_lt] at hup_e
  linarith

/-- **Theorem 2** (`thm:sharp`, concrete BB84 limit): for any local supremum `Δ(q)` bounded above
by `theorem1U q (4 q + q^2)` and bounded below by the concrete separable two-qubit witness
`witnessState 1`, `lim_{q ↓ 0} q ln Δ(q) / ln(1/q) = -1/4`. -/
theorem theorem2_concrete_bb84 (Δ : ℝ → ℝ)
    (hupper : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0), Δ q ≤ theorem1U q (4 * 1 * q + q ^ 2))
    (hsep : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2),
        relEntropyNat (witnessEnvOut (bb84Law q) 1 t)
          (kronMat (witnessMarginal t) (Matrix.diagonal (fun i => (bb84Law q i : ℂ)))) -
        relEntropyNat (pauliExt (bb84Law q) 2 (witnessMat 1 t))
          (kronMat (maxMixedN 1).mat (witnessMarginal t)) ≤ Δ q) :
    Tendsto (fun q => q * Real.log (Δ q) / Real.log (1 / q))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(1 / 4 : ℝ))) := by
  let z : ℝ → ℝ := fun q => 4 * q * (1 - q)
  let D' : ℝ → ℝ := fun q => (1 - 2 * q) * Real.log ((1 - q) / q)
  have hobs : ∀ᶠ q in nhdsWithin 0 (Set.Ioi 0),
      ∀ t : ℝ, 0 < t → t < 1 / 2 →
        t * (1 - t) * z q * Real.log (1 / t) - t * D' q ≤ Δ q := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4), hsep]
      with q hq hq_ioo hsep_q t ht0 ht1
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have hq_lt : q < 1 / 2 := by linarith [hq_ioo.2]
    have hp_pos : ∀ i, 0 < bb84Law q i := bb84Law_pos hq0 (by linarith)
    have hlam : pauliMultiplier (bb84Law q) 1 = 1 - 2 * q := by
      rw [pauliMultiplier_bb84]; simp [pauliWeight]
    have hlam_lt : |pauliMultiplier (bb84Law q) 1| < 1 := by rw [hlam, abs_lt]; constructor <;> linarith
    have hz_eq : 1 - pauliMultiplier (bb84Law q) 1 ^ 2 = z q := by rw [hlam]; dsimp [z]; ring
    have hD_eq : klDivNat (fun i => bb84Law q (pauliXor i 1)) (bb84Law q) = D' q := by
      unfold klDivNat bb84Law pauliXor
      simp only [Fin.sum_univ_four, D']
      have h1 : Real.log ((q * (1 - q)) / ((1 - q) ^ 2)) = -Real.log ((1 - q) / q) := by
        rw [show q * (1 - q) / (1 - q) ^ 2 = ((1 - q) / q)⁻¹ by field_simp [hq0.ne', (show 1 - q ≠ 0 by linarith)]]
        exact Real.log_inv _
      have h2 : Real.log ((1 - q) ^ 2 / (q * (1 - q))) = Real.log ((1 - q) / q) := by
        congr 1; field_simp [hq0.ne', (show 1 - q ≠ 0 by linarith)]
      have h3 : Real.log (q ^ 2 / (q * (1 - q))) = -Real.log ((1 - q) / q) := by
        rw [show q ^ 2 / (q * (1 - q)) = ((1 - q) / q)⁻¹ by field_simp [hq0.ne', (show 1 - q ≠ 0 by linarith)]]
        exact Real.log_inv _
      have h4 : Real.log ((q * (1 - q)) / q ^ 2) = Real.log ((1 - q) / q) := by
        congr 1; field_simp [hq0.ne', (show 1 - q ≠ 0 by linarith)]
      rw [h1, h2, h3, h4]; ring
    have h1 := witnessState_localGap_ge (bb84Law q) hp_pos (bb84Law_sum q) 1 (by decide) ht0 ht1 hlam_lt
    rw [hz_eq, hD_eq] at h1
    exact le_trans h1 (hsep_q t ht0 ht1)
  have hz_lim : Tendsto (fun q => z q / q) (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * 1)) := by
    have heq : (fun q => z q / q) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] (fun q => 4 * (1 - q)) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : q ≠ 0 := (Set.mem_Ioi.mp hq).ne'
      dsimp [z]; field_simp [hq0]
    rw [tendsto_congr' heq]
    have hcont : Continuous (fun q : ℝ => 4 * (1 - q)) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hD_lim : Tendsto (fun q => D' q / Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hinv_top : Tendsto (fun q : ℝ => 1 / q) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
      simpa [one_div] using tendsto_inv_nhdsGT_zero
    have hlog_top : Tendsto (fun q : ℝ => Real.log (1 / q)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Real.tendsto_log_atTop.comp hinv_top
    have h1m : Tendsto (fun q : ℝ => 1 - 2 * q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hcont : Continuous (fun q : ℝ => 1 - 2 * q) := by fun_prop
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlog1m : Tendsto (fun q : ℝ => Real.log (1 - q)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun q : ℝ => 1 - q) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hcont : Continuous (fun q : ℝ => 1 - q) := by fun_prop
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    have hrat0 : Tendsto (fun q : ℝ => Real.log (1 - q) / Real.log (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      hlog1m.div_atTop hlog_top
    have hrat1 : Tendsto (fun q : ℝ => (1 - 2 * q) * (1 + Real.log (1 - q) / Real.log (1 / q)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using h1m.mul (tendsto_const_nhds.add hrat0)
    refine hrat1.congr' ?_
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hlog_top.eventually_gt_atTop 1] with q hq hq_ioo hlog1
    have hq0 : 0 < q := Set.mem_Ioi.mp hq
    have h1q : 0 < 1 - q := by linarith [hq_ioo.2]
    have hlog_ne : Real.log (1 / q) ≠ 0 := by linarith
    have hlog_eq : Real.log ((1 - q) / q) = Real.log (1 - q) + Real.log (1 / q) := by
      rw [show (1 - q) / q = (1 - q) * (1 / q) by ring, Real.log_mul h1q.ne' (by positivity)]
    dsimp [D']
    rw [hlog_eq]
    field_simp [hlog_ne]; ring
  simpa using theorem2_sharp_local_limit (c := 1) (by norm_num) Δ Δ z D'
    (Eventually.of_forall fun _ => le_rfl) hupper hobs hz_lim hD_lim

end

end InfoTheory.PaperProofs.PauliHashingGap
