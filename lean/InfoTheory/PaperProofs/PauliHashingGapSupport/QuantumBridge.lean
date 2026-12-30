import InfoTheory.PaperProofs.PauliHashingGapSupport.ResolventHessian

/-!
# Core.Quantum Matrix-Level Bridge for Lemma 1 and Theorem 1

Connects the Pauli channel definitions and analytic theorems in `PauliHashingGapSupport` directly
to `InfoTheory.Core.Quantum` (`QuantumChannel`, `DensityMatrix`, `channelPowerApply`,
`channelPowerCompApply`, `coherentInfoN`, `coherentInfoRegN`, `quantumCapacity`):
- Realizes every qubit Pauli law `p : Fin 4 → ℝ` as a `QuantumChannel 2 2` (`pauliQuantumChannel`)
  whose `applyMat` and `complementaryMat` coincide identically with `pauliB p` and `pauliE p`.
- Proves the exact `n`-qubit maximally mixed output identities, the product-law entropy
  additivity `shannonEntNat (prodProb p n) = n * shannonEntNat p`, and the exact hashing-gain
  identity `ln 2 * coherentInfoN N n η - n * hashingRate p = L_E - L_B` (eq. (2)).
- Proves the bipartite Pauli decomposition `ρ = (1/2) (I ⊗ σ + ∑_{k ≠ 0} P_k ⊗ J_k)`,
  the contraction column-norm bound `∑_j |(K_k)_{jl}|^2 ≤ 1` from positivity of `ρ`,
  and the exact BKM/arithmetic quadratic form expansions (eq. (5)) for `(B ⊗ id)(ρ)` and `(E ⊗ id)(ρ)`.
- Connects Theorem 1 directly to `Core.Quantum.coherentInfoRegN` and `Core.Quantum.quantumCapacity`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Realizing Pauli channels as `Core.Quantum.QuantumChannel 2 2` -/

/-- A qubit Pauli channel with error law `p : Fin 4 → ℝ` realized as a `QuantumChannel 2 2`
with Kraus operators `K_i = √(p_i) P_i`. -/
def pauliQuantumChannel (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) : QuantumChannel 2 2 where
  numKraus := 4
  kraus := fun i => ((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i
  tracePreserving := by
    have hterm : ∀ i : Fin 4,
        (((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i)ᴴ * (((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i) =
          (p i : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro i
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (pauliMat_isHermitian i).eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        pauliMat_mul_self i, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]
    simp_rw [hterm]
    rw [← Finset.sum_smul]
    have hsumC : (∑ i : Fin 4, (p i : ℂ)) = 1 := by exact_mod_cast hp_sum
    rw [hsumC, one_smul]

theorem pauliQuantumChannel_applyMat (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliQuantumChannel p hp_nn hp_sum).applyMat M = pauliB p M := by
  unfold QuantumChannel.applyMat pauliB pauliQuantumChannel
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (pauliMat_isHermitian i).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]

theorem pauliQuantumChannel_complementaryMat (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (pauliQuantumChannel p hp_nn hp_sum).complementaryMat M = pauliE p M := by
  ext i j
  change (((((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i) * M *
    ((((Real.sqrt (p j) : ℝ) : ℂ) • pauliMat j)ᴴ)).trace) =
    ((Real.sqrt (p i * p j) : ℝ) : ℂ) * (pauliMat j * pauliMat i * M).trace
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (pauliMat_isHermitian j).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_comm (Real.sqrt (p j)), ← Real.sqrt_mul (hp_nn i),
    Matrix.trace_mul_comm (pauliMat i * M) (pauliMat j), Matrix.mul_assoc]

/-! ### `n`-qubit maximally mixed state and product Pauli error law -/

/-- `n`-qubit maximally mixed density matrix `π^{⊗ n} = 2^{-n} I`. -/
def maxMixedN (n : ℕ) : DensityMatrix (2 ^ n) where
  mat := (((1 / (2 ^ n : ℝ) : ℝ) : ℂ)) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  posSemidef := by
    have hnn : 0 ≤ (1 / (2 ^ n : ℝ)) := by positivity
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_one]
    · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have h1 : (0 : ℂ) ≤ star x ⬝ᵥ x := by
        have hdot : star x ⬝ᵥ x = ((∑ i : Fin (2 ^ n), ‖x i‖ ^ 2 : ℝ) : ℂ) := by
          simp [dotProduct, Complex.conj_mul']
        rw [hdot, Complex.le_def]
        exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact Finset.sum_nonneg fun i _ => sq_nonneg _,
               by rw [Complex.zero_im, Complex.ofReal_im]⟩
      have hc : (0 : ℂ) ≤ ((1 / (2 ^ n : ℝ) : ℝ) : ℂ) := by
        rw [Complex.le_def]
        exact ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact hnn,
               by rw [Complex.zero_im, Complex.ofReal_im]⟩
      exact mul_nonneg hc h1
  trace_one := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    have hne : ((2 ^ n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'
    simp only [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    push_cast
    field_simp [hne]

/-- Base-4 digit extraction matching `Core.Quantum.channelPowerCompApply` for `numKraus = 4`. -/
def base4Digit (n : ℕ) (idx : Fin (4 ^ n)) (i : Fin n) : Fin 4 :=
  ⟨(idx.1 / 4 ^ i.1) % 4, Nat.mod_lt _ (by norm_num)⟩

/-- Product error probability `p^{⊗ n}(idx) = ∏_i p(base4Digit n idx i)`. -/
def prodProb (p : Fin 4 → ℝ) (n : ℕ) (idx : Fin (4 ^ n)) : ℝ :=
  ∏ i : Fin n, p (base4Digit n idx i)

theorem prodProb_nonneg {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i) (n : ℕ) (idx : Fin (4 ^ n)) :
    0 ≤ prodProb p n idx :=
  Finset.prod_nonneg fun i _ => hp_nn _

theorem prodProb_pos {p : Fin 4 → ℝ} (hp_pos : ∀ i, 0 < p i) (n : ℕ) (idx : Fin (4 ^ n)) :
    0 < prodProb p n idx :=
  Finset.prod_pos fun i _ => hp_pos _

/-- Bijection between `Fin (4 ^ n)` and `Fin n → Fin 4` via base-4 digits. -/
def base4Equiv : (n : ℕ) → Fin (4 ^ n) ≃ (Fin n → Fin 4)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => ⟨0, by norm_num⟩
      left_inv := fun x => by ext; have := x.2; omega
      right_inv := fun f => by ext i; exact Fin.elim0 i }
  | n + 1 =>
    { toFun := fun idx i =>
        if h : i.1 = 0 then ⟨idx.1 % 4, Nat.mod_lt _ (by norm_num)⟩
        else base4Equiv n ⟨idx.1 / 4, by
          have hlt : idx.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact idx.2
          exact Nat.div_lt_of_lt_mul hlt⟩ ⟨i.1 - 1, by omega⟩
      invFun := fun f =>
        ⟨(f ⟨0, Nat.zero_lt_succ n⟩).1 + 4 * ((base4Equiv n).symm (fun j => f j.succ)).1, by
          have h0 := (f ⟨0, Nat.zero_lt_succ n⟩).2
          have h1 := ((base4Equiv n).symm (fun j => f j.succ)).2
          rw [pow_succ']
          omega⟩
      left_inv := fun idx => by
        ext
        have hrec : (fun j : Fin n =>
            if h : j.succ.1 = 0 then ⟨idx.1 % 4, Nat.mod_lt _ (by norm_num)⟩
            else base4Equiv n ⟨idx.1 / 4, by
              have hlt : idx.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact idx.2
              exact Nat.div_lt_of_lt_mul hlt⟩ ⟨j.succ.1 - 1, by omega⟩) =
            base4Equiv n ⟨idx.1 / 4, by
              have hlt : idx.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact idx.2
              exact Nat.div_lt_of_lt_mul hlt⟩ := by
          ext j; simp
        change (if h : (0 : ℕ) = 0 then ⟨idx.1 % 4, Nat.mod_lt _ (by norm_num)⟩
          else base4Equiv n ⟨idx.1 / 4, _⟩ ⟨0 - 1, _⟩).1 +
          4 * ((base4Equiv n).symm (fun j : Fin n =>
            if h : j.succ.1 = 0 then ⟨idx.1 % 4, Nat.mod_lt _ (by norm_num)⟩
            else base4Equiv n ⟨idx.1 / 4, by
              have hlt : idx.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact idx.2
              exact Nat.div_lt_of_lt_mul hlt⟩ ⟨j.succ.1 - 1, by omega⟩)).1 = idx.1
        rw [hrec, (base4Equiv n).symm_apply_apply]
        simp only [↓reduceDIte]
        have := Nat.mod_add_div idx.1 4
        omega
      right_inv := fun f => by
        ext i
        by_cases h : i.1 = 0
        · have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h
          subst hi0
          simp only [↓reduceDIte]
          have h0 := (f ⟨0, Nat.zero_lt_succ n⟩).2
          omega
        · simp only [h, ↓reduceDIte]
          have hdiv : ((f ⟨0, Nat.zero_lt_succ n⟩).1 + 4 * ((base4Equiv n).symm (fun j => f j.succ)).1) / 4 =
              ((base4Equiv n).symm (fun j => f j.succ)).1 := by
            have h0 := (f ⟨0, Nat.zero_lt_succ n⟩).2
            omega
          have hlt_n : ((f ⟨0, Nat.zero_lt_succ n⟩).1 +
              4 * ((base4Equiv n).symm (fun j => f j.succ)).1) / 4 < 4 ^ n := by
            rw [hdiv]; exact ((base4Equiv n).symm (fun j => f j.succ)).2
          have hfin : (⟨((f ⟨0, Nat.zero_lt_succ n⟩).1 +
              4 * ((base4Equiv n).symm (fun j => f j.succ)).1) / 4, hlt_n⟩ : Fin (4 ^ n)) =
              (base4Equiv n).symm (fun j => f j.succ) := Fin.ext hdiv
          rw [hfin, (base4Equiv n).apply_symm_apply]
          have hi_eq : (⟨i.1 - 1, by omega⟩ : Fin n).succ = i :=
            Fin.ext (by change (i.1 - 1) + 1 = i.1; omega)
          rw [hi_eq] }

theorem base4Equiv_eq_base4Digit : ∀ (n : ℕ) (idx : Fin (4 ^ n)) (i : Fin n),
    base4Equiv n idx i = base4Digit n idx i
  | 0, _, i => Fin.elim0 i
  | n + 1, idx, i => by
    change (if h : i.1 = 0 then ⟨idx.1 % 4, Nat.mod_lt _ (by norm_num)⟩
      else base4Equiv n ⟨idx.1 / 4, by
        have hlt : idx.1 < 4 * 4 ^ n := by rw [← pow_succ']; exact idx.2
        exact Nat.div_lt_of_lt_mul hlt⟩ ⟨i.1 - 1, by omega⟩) = base4Digit (n + 1) idx i
    by_cases h : i.1 = 0
    · simp [h, base4Digit]
    · simp only [h, ↓reduceDIte]
      rw [base4Equiv_eq_base4Digit n]
      unfold base4Digit
      ext
      simp only [Nat.div_div_eq_div_mul]
      have hpow : 4 * 4 ^ (i.1 - 1) = 4 ^ i.1 := by
        cases hi : i.1 with
        | zero => exact absurd hi h
        | succ m => simp [pow_succ']
      rw [hpow]

theorem prodProb_sum {p : Fin 4 → ℝ} (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) :
    ∑ idx : Fin (4 ^ n), prodProb p n idx = 1 := by
  have h1 : ∑ idx : Fin (4 ^ n), prodProb p n idx =
      ∑ f : Fin n → Fin 4, ∏ i : Fin n, p (f i) := by
    refine Fintype.sum_equiv (base4Equiv n) _ _ fun idx => ?_
    unfold prodProb
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [base4Equiv_eq_base4Digit]
  rw [h1, ← Fintype.prod_sum]
  simp [hp_sum]

theorem shannonEntNat_prodProb {p : Fin 4 → ℝ} (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) :
    shannonEntNat (prodProb p n) = (n : ℝ) * shannonEntNat p := by
  have h1 : shannonEntNat (prodProb p n) =
      ∑ f : Fin n → Fin 4, -((∏ i : Fin n, p (f i)) * Real.log (∏ i : Fin n, p (f i))) := by
    unfold shannonEntNat
    refine Fintype.sum_equiv (base4Equiv n) _ _ fun idx => ?_
    have hprod : prodProb p n idx = ∏ i : Fin n, p (base4Equiv n idx i) := by
      unfold prodProb
      refine Finset.prod_congr rfl fun i _ => by rw [base4Equiv_eq_base4Digit]
    rw [hprod]
  rw [h1]
  clear h1
  induction n with
  | zero => simp [shannonEntNat]
  | succ m ih =>
    -- Split Fin (m + 1) → Fin 4 into Fin 4 × (Fin m → Fin 4)
    let e : (Fin (m + 1) → Fin 4) ≃ Fin 4 × (Fin m → Fin 4) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun pair => Fin.cons pair.1 pair.2
        left_inv := fun f => by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨a, g⟩ => by ext <;> simp }
    have hsplit :
        ∑ f : Fin (m + 1) → Fin 4, -((∏ i : Fin (m + 1), p (f i)) * Real.log (∏ i : Fin (m + 1), p (f i))) =
        ∑ a : Fin 4, ∑ g : Fin m → Fin 4,
          -((p a * ∏ j : Fin m, p (g j)) * Real.log (p a * ∏ j : Fin m, p (g j))) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ fun f => ?_
      simp [e, Fin.prod_univ_succ]
    rw [hsplit]
    have hterm : ∀ (a : Fin 4) (g : Fin m → Fin 4),
        -((p a * ∏ j : Fin m, p (g j)) * Real.log (p a * ∏ j : Fin m, p (g j))) =
        -(p a * Real.log (p a)) * (∏ j : Fin m, p (g j)) +
        p a * -((∏ j : Fin m, p (g j)) * Real.log (∏ j : Fin m, p (g j))) := by
      intro a g
      by_cases ha : p a = 0
      · simp [ha]
      by_cases hg : ∏ j : Fin m, p (g j) = 0
      · simp [hg]
      rw [Real.log_mul ha hg]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hprod_sum : ∑ g : Fin m → Fin 4, ∏ j : Fin m, p (g j) = 1 := by
      rw [← Fintype.prod_sum]; simp [hp_sum]
    simp_rw [hprod_sum, mul_one]
    have hsum2 : ∑ a : Fin 4, p a *
        (∑ g : Fin m → Fin 4, -((∏ j : Fin m, p (g j)) * Real.log (∏ j : Fin m, p (g j)))) =
        (m : ℝ) * shannonEntNat p := by
      calc ∑ a : Fin 4, p a * (∑ g : Fin m → Fin 4, -((∏ j : Fin m, p (g j)) * Real.log (∏ j : Fin m, p (g j))))
          = ∑ a : Fin 4, p a * ((m : ℝ) * shannonEntNat p) :=
            Finset.sum_congr rfl fun a _ => congrArg (p a * ·) ih
        _ = (∑ a : Fin 4, p a) * ((m : ℝ) * shannonEntNat p) := (Finset.sum_mul _ _ _).symm
        _ = (m : ℝ) * shannonEntNat p := by rw [hp_sum, one_mul]
    rw [hsum2]
    unfold shannonEntNat
    push_cast
    ring

/-! ### `kronPowerMat` Pauli algebra and `Core.Quantum` Eq. (2) identity -/

theorem kronMat_smul_left {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat (c • A) B = c • kronMat A B := by
  ext i j; simp [kronMat, mul_assoc]

theorem kronMat_smul_right {m₁ n₁ m₂ n₂ : ℕ} (c : ℂ)
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    kronMat A (c • B) = c • kronMat A B := by
  ext i j; simp [kronMat]; ring

theorem kronPowerMat_smul {d₁ d₂ : ℕ} (n : ℕ) (c : Fin n → ℂ)
    (f : Fin n → Matrix (Fin d₂) (Fin d₁) ℂ) :
    kronPowerMat n (fun i => c i • f i) = (∏ i : Fin n, c i) • kronPowerMat n f := by
  induction n with
  | zero =>
    simp only [kronPowerMat, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | succ m ih =>
    simp only [kronPowerMat, ih, kronMat_smul_left, kronMat_smul_right, smul_smul]
    congr 1
    rw [Fin.prod_univ_castSucc, mul_comm]

theorem kronPowerMat_pauli_isHermitian (n : ℕ) (s : Fin n → Fin 4) :
    (kronPowerMat n (fun i => pauliMat (s i))).IsHermitian := by
  induction n with
  | zero =>
    rw [Matrix.IsHermitian]; ext i j; simp [kronPowerMat, Matrix.conjTranspose_apply]
  | succ m ih =>
    simp only [kronPowerMat]
    exact kronMat_isHermitian (ih fun i => s i.castSucc) (pauliMat_isHermitian _)

theorem kronPowerMat_pauli_mul_self (n : ℕ) (s : Fin n → Fin 4) :
    kronPowerMat n (fun i => pauliMat (s i)) * kronPowerMat n (fun i => pauliMat (s i)) = 1 := by
  induction n with
  | zero =>
    ext i j
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    simp [kronPowerMat, Matrix.mul_apply]
  | succ m ih =>
    change kronMat (kronPowerMat m (fun i => pauliMat (s i.castSucc))) (pauliMat (s (Fin.last m))) *
      kronMat (kronPowerMat m (fun i => pauliMat (s i.castSucc))) (pauliMat (s (Fin.last m))) =
      (1 : Matrix (Fin (2 ^ m * 2)) (Fin (2 ^ m * 2)) ℂ)
    rw [kronMat_mul, ih (fun i => s i.castSucc), pauliMat_mul_self, kronMat_one]

theorem kronPowerMat_pauli_trace_mul (n : ℕ) (s t : Fin n → Fin 4) :
    (kronPowerMat n (fun i => pauliMat (s i)) * kronPowerMat n (fun i => pauliMat (t i))).trace =
      if s = t then ((2 ^ n : ℝ) : ℂ) else 0 := by
  induction n with
  | zero =>
    have hst : s = t := funext fun i => Fin.elim0 i
    simp [hst, kronPowerMat, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  | succ m ih =>
    change (kronMat (kronPowerMat m (fun i => pauliMat (s i.castSucc))) (pauliMat (s (Fin.last m))) *
      kronMat (kronPowerMat m (fun i => pauliMat (t i.castSucc))) (pauliMat (t (Fin.last m)))).trace = _
    rw [kronMat_mul, kronMat_trace, ih (fun i => s i.castSucc) (fun i => t i.castSucc), pauliMat_trace_mul]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte, pow_succ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
    · have hne : (fun i : Fin m => s i.castSucc) ≠ (fun i : Fin m => t i.castSucc) ∨
          s (Fin.last m) ≠ t (Fin.last m) := by
        by_contra h
        push_neg at h
        apply hst
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact h.2
        · intro j; exact congrFun h.1 j
      simp only [hst, ↓reduceIte]
      rcases hne with h1 | h2
      · simp [h1]
      · simp [h2]

/-- `B^{⊗ n}(π^{⊗ n}) = π^{⊗ n}` for any qubit Pauli channel. -/
theorem channelPowerApply_pauli_maxMixedN (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) :
    channelPowerApply (pauliQuantumChannel p hp_nn hp_sum) n (maxMixedN n).mat = (maxMixedN n).mat := by
  unfold channelPowerApply pauliQuantumChannel maxMixedN
  dsimp only
  have hterm : ∀ s : Fin n → Fin 4,
      let K := kronPowerMat n (fun i => ((Real.sqrt (p (s i)) : ℝ) : ℂ) • pauliMat (s i))
      K * (((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) * Kᴴ =
        ((∏ i : Fin n, p (s i) : ℝ) : ℂ) •
          (((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
    intro s
    dsimp only
    rw [kronPowerMat_smul]
    let P := kronPowerMat n (fun i => pauliMat (s i))
    have hPH : Pᴴ = P := (kronPowerMat_pauli_isHermitian n s).eq
    have hPP : P * P = 1 := kronPowerMat_pauli_mul_self n s
    have hprodC : (∏ i : Fin n, ((Real.sqrt (p (s i)) : ℝ) : ℂ)) =
        ((∏ i : Fin n, Real.sqrt (p (s i)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
    rw [hprodC, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPH,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.smul_mul, smul_smul, smul_smul, smul_smul]
    change _ • (P * P) = _
    rw [hPP]
    congr 1
    have hsq : (∏ i : Fin n, Real.sqrt (p (s i))) * (∏ i : Fin n, Real.sqrt (p (s i))) =
        ∏ i : Fin n, p (s i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (hp_nn (s i))
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [← hsq]
  simp_rw [hterm]
  rw [← Finset.sum_smul]
  have hsum : ∑ s : Fin n → Fin 4, ((∏ i : Fin n, p (s i) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, ← Fintype.prod_sum]
    simp [hp_sum]
  rw [hsum, one_smul]

/-- The diagonal of `E^{⊗ n}(η)` is `p^{⊗ n}` for EVERY `n`-qubit density matrix `η`. -/
theorem channelPowerCompApply_pauli_diag (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (η : DensityMatrix (2 ^ n)) (idx : Fin (4 ^ n)) :
    channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) n η.mat idx idx =
      (prodProb p n idx : ℂ) := by
  unfold channelPowerCompApply pauliQuantumChannel
  dsimp only [Matrix.of_apply]
  let s : Fin n → Fin 4 := fun i => base4Digit n idx i
  have hK : kronPowerMat n (fun i => ((Real.sqrt (p (s i)) : ℝ) : ℂ) • pauliMat (s i)) =
      ((∏ i : Fin n, Real.sqrt (p (s i)) : ℝ) : ℂ) • kronPowerMat n (fun i => pauliMat (s i)) := by
    rw [kronPowerMat_smul, Complex.ofReal_prod]
  change (kronPowerMat n (fun i => ((Real.sqrt (p (s i)) : ℝ) : ℂ) • pauliMat (s i)) * η.mat *
    (kronPowerMat n (fun i => ((Real.sqrt (p (s i)) : ℝ) : ℂ) • pauliMat (s i)))ᴴ).trace = _
  rw [hK]
  let P := kronPowerMat n (fun i => pauliMat (s i))
  have hPH : Pᴴ = P := (kronPowerMat_pauli_isHermitian n s).eq
  have hPP : P * P = 1 := kronPowerMat_pauli_mul_self n s
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hPH,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul]
  have hsq : (∏ i : Fin n, Real.sqrt (p (s i))) * (∏ i : Fin n, Real.sqrt (p (s i))) =
      prodProb p n idx := by
    unfold prodProb
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Real.mul_self_sqrt (hp_nn (s i))
  have htr : (P * η.mat * P).trace = 1 := by
    rw [Matrix.trace_mul_comm (P * η.mat) P, ← Matrix.mul_assoc, hPP, Matrix.one_mul, η.trace_one]
  rw [hsq, htr, mul_one]

/-- `E^{⊗ n}(π^{⊗ n}) = diag(p^{⊗ n})` for any qubit Pauli channel. -/
theorem channelPowerCompApply_pauli_maxMixedN (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) :
    channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) n (maxMixedN n).mat =
      Matrix.diagonal (fun idx => (prodProb p n idx : ℂ)) := by
  ext idx₁ idx₂
  let idx₁' : Fin (4 ^ n) := idx₁
  let idx₂' : Fin (4 ^ n) := idx₂
  have h1 : channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) n (maxMixedN n).mat idx₁' idx₂' =
      if idx₁' = idx₂' then (prodProb p n idx₁' : ℂ) else 0 := by
    by_cases h : idx₁' = idx₂'
    · subst h
      rw [if_pos rfl]
      exact channelPowerCompApply_pauli_diag p hp_nn hp_sum n (maxMixedN n) idx₁'
    · rw [if_neg h]
      unfold channelPowerCompApply pauliQuantumChannel maxMixedN
      dsimp only [Matrix.of_apply]
      let s₁ : Fin n → Fin 4 := fun i => base4Digit n idx₁' i
      let s₂ : Fin n → Fin 4 := fun i => base4Digit n idx₂' i
      have hs_ne : s₁ ≠ s₂ := by
        intro heq
        apply h
        apply (base4Equiv n).injective
        funext i
        rw [base4Equiv_eq_base4Digit n idx₁' i, base4Equiv_eq_base4Digit n idx₂' i]
        exact congrFun heq i
      change (kronPowerMat n (fun i => ((Real.sqrt (p (s₁ i)) : ℝ) : ℂ) • pauliMat (s₁ i)) *
        (((1 / (2 ^ n : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) *
        (kronPowerMat n (fun i => ((Real.sqrt (p (s₂ i)) : ℝ) : ℂ) • pauliMat (s₂ i)))ᴴ).trace = 0
      rw [kronPowerMat_smul, kronPowerMat_smul]
      let P₁ := kronPowerMat n (fun i => pauliMat (s₁ i))
      let P₂ := kronPowerMat n (fun i => pauliMat (s₂ i))
      have hP₂H : P₂ᴴ = P₂ := (kronPowerMat_pauli_isHermitian n s₂).eq
      rw [Matrix.conjTranspose_smul, hP₂H, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, kronPowerMat_pauli_trace_mul n s₁ s₂, if_neg hs_ne,
        smul_zero, smul_zero, smul_zero]
  change channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) n (maxMixedN n).mat idx₁' idx₂' =
    Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ)) idx₁' idx₂'
  rw [h1]
  by_cases h : idx₁' = idx₂'
  · subst h; rw [if_pos rfl, Matrix.diagonal_apply_eq]
  · rw [if_neg h, Matrix.diagonal_apply_ne _ h]

/-- Exact coherent information of the maximally mixed state `π^{⊗ n}` equals `n · R_hash(p)` in nats. -/
theorem coherentInfoN_pauli_maxMixedN (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) :
    Real.log 2 * coherentInfoN (pauliQuantumChannel p hp_nn hp_sum) n (maxMixedN n) =
      (n : ℝ) * hashingRate p := by
  unfold coherentInfoN hashingRate
  rw [mul_sub, channelPowerApply_pauli_maxMixedN, channelPowerCompApply_pauli_maxMixedN]
  have hB : Real.log 2 * matEntropy (maxMixedN n).mat = (n : ℝ) * Real.log 2 := by
    have hdiag : (maxMixedN n).mat = Matrix.diagonal (fun _ : Fin (2 ^ n) => ((1 / (2 ^ n : ℝ) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [maxMixedN, h]
    change vnEntropyNat (maxMixedN n).mat = (n : ℝ) * Real.log 2
    rw [hdiag, vnEntropyNat_diag (fun _ => 1 / (2 ^ n : ℝ)) (fun _ => by positivity) (by simp)]
    unfold shannonEntNat
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      Real.log_inv, Real.log_pow]
    have hne : (2 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num : (0 : ℝ) < 2) n).ne'
    push_cast
    field_simp [hne]
  have hE : Real.log 2 * matEntropy (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))) =
      (n : ℝ) * shannonEntNat p := by
    change vnEntropyNat (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))) = _
    rw [vnEntropyNat_diag (prodProb p n) (prodProb_nonneg hp_nn n) (prodProb_sum hp_sum n),
      shannonEntNat_prodProb hp_nn hp_sum n]
  change Real.log 2 * matEntropy (maxMixedN n).mat -
      Real.log 2 * matEntropy (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))) =
      (n : ℝ) * (Real.log 2 - shannonEntNat p)
  rw [hB, hE]; ring

/-- Lower bound `R_hash(p) ≤ (ln 2) Q_n(N)` for every `n ≥ 1` directly on `Core.Quantum.coherentInfoRegN`. -/
theorem hashingRate_le_coherentInfoRegN (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (hn : 0 < n) :
    hashingRate p ≤ Real.log 2 * coherentInfoRegN (pauliQuantumChannel p hp_nn hp_sum) n := by
  let N := pauliQuantumChannel p hp_nn hp_sum
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbdd : BddAbove { r : ℝ | ∃ ρ : DensityMatrix (2 ^ n), r = coherentInfoN N n ρ / (n : ℝ) } := by
    refine ⟨Real.log 2 / Real.log 2 + 1, ?_⟩
    rintro r ⟨ρ, rfl⟩
    have hle := coherentInfoN_le N n ρ
    have hlog2_2 : log2 (2 : ℕ) = 1 := by
      unfold log2; norm_num
    rw [hlog2_2, mul_one] at hle
    have h1 : coherentInfoN N n ρ / (n : ℝ) ≤ (n : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hle hn_pos.le
    rw [div_self hn_pos.ne'] at h1
    linarith [div_self hlog2.ne']
  have hmem : coherentInfoN N n (maxMixedN n) / (n : ℝ) ∈
      { r : ℝ | ∃ ρ : DensityMatrix (2 ^ n), r = coherentInfoN N n ρ / (n : ℝ) } :=
    ⟨maxMixedN n, rfl⟩
  have hle : coherentInfoN N n (maxMixedN n) / (n : ℝ) ≤ coherentInfoRegN N n :=
    le_csSup hbdd hmem
  have hmul := mul_le_mul_of_nonneg_left hle hlog2.le
  have heq : Real.log 2 * (coherentInfoN N n (maxMixedN n) / (n : ℝ)) = hashingRate p := by
    rw [mul_div_assoc', coherentInfoN_pauli_maxMixedN p hp_nn hp_sum n]
    field_simp [hn_pos.ne']
  linarith

/-- Helper: `relEntropyNat V (diag w) = -vnEntropyNat V - ∑ i, (V i i).re * ln (w i)`
for any positive diagonal target `W = diag(w)`. -/
theorem relEntropyNat_diagonal_target {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (w : Fin d → ℝ) (hw_pos : ∀ i, 0 < w i) :
    relEntropyNat V (Matrix.diagonal (fun i => (w i : ℂ))) =
      -vnEntropyNat V - ∑ i : Fin d, (V i i).re * Real.log (w i) := by
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  change relEntropyNat V W = -vnEntropyNat V - ∑ i : Fin d, (V i i).re * Real.log (w i)
  have hW_H : W.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
    ext i j; by_cases h : i = j <;> simp [W, h]
  unfold relEntropyNat
  rw [dite_eq_left hW_H]
  apply congrArg (fun x => -vnEntropyNat V - x)
  let U : Matrix (Fin d) (Fin d) ℂ := hW_H.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW_H.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_H.eigenvectorUnitary.2
  have hWspec : W = U * Matrix.diagonal (fun k => (hW_H.eigenvalues k : ℂ)) * Uᴴ := by
    have h := hW_H.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  have hUW : ∀ i j, U i j ≠ 0 → w i = hW_H.eigenvalues j := by
    intro i j hij
    have hWU : W * U = U * Matrix.diagonal (fun k => (hW_H.eigenvalues k : ℂ)) := by
      calc W * U = (U * Matrix.diagonal (fun k => (hW_H.eigenvalues k : ℂ)) * Uᴴ) * U :=
            congrArg (· * U) hWspec
        _ = U * Matrix.diagonal (fun k => (hW_H.eigenvalues k : ℂ)) * (Uᴴ * U) := by
            rw [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k => (hW_H.eigenvalues k : ℂ)) := by
            rw [hU'U, Matrix.mul_one]
    have hent := congrFun (congrFun hWU i) j
    simp only [W, Matrix.diagonal_mul, Matrix.mul_diagonal] at hent
    have hC : (w i : ℂ) = (hW_H.eigenvalues j : ℂ) :=
      mul_right_cancel₀ hij (by linear_combination hent)
    exact_mod_cast hC
  let Dlog : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun j => (Real.log (hW_H.eigenvalues j) : ℂ))
  have hlogW : U * Dlog * Uᴴ = Matrix.diagonal (fun i => (Real.log (w i) : ℂ)) := by
    ext i k
    rw [Matrix.mul_apply]
    have hsum : ∑ j : Fin d, (U * Dlog) i j * Uᴴ j k =
        (Real.log (w i) : ℂ) * ∑ j : Fin d, U i j * Uᴴ j k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Dlog, Matrix.mul_diagonal]
      by_cases hij : U i j = 0
      · simp [hij]
      · rw [hUW i j hij]; ring
    rw [hsum]
    have hUU_ik : ∑ j : Fin d, U i j * Uᴴ j k = (1 : Matrix (Fin d) (Fin d) ℂ) i k := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hUU i) k
    rw [hUU_ik]; by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  have htr_eq :
      (∑ j : Fin d, ((Uᴴ * V * U) j j) * (Real.log (hW_H.eigenvalues j) : ℂ)) =
      ∑ i : Fin d, V i i * (Real.log (w i) : ℂ) := by
    have h1 : (∑ j : Fin d, ((Uᴴ * V * U) j j) * (Real.log (hW_H.eigenvalues j) : ℂ)) =
        ((Uᴴ * V * U) * Dlog).trace := by
      simp [Dlog, Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    have h2 : ((Uᴴ * V * U) * Dlog).trace = (V * (U * Dlog * Uᴴ)).trace := by
      calc ((Uᴴ * V * U) * Dlog).trace
          = (Uᴴ * (V * U * Dlog)).trace := by simp [Matrix.mul_assoc]
        _ = ((V * U * Dlog) * Uᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (V * (U * Dlog * Uᴴ)).trace := by simp [Matrix.mul_assoc]
    rw [h1, h2, hlogW]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  have hre := congrArg Complex.re htr_eq
  rw [Complex.re_sum, Complex.re_sum] at hre
  have hL : ∑ j : Fin d, ((Uᴴ * V * U) j j).re * Real.log (hW_H.eigenvalues j) =
      ∑ j : Fin d, ((Uᴴ * V * U) j j * (Real.log (hW_H.eigenvalues j) : ℂ)).re :=
    Finset.sum_congr rfl fun j _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hR : ∑ i : Fin d, (V i i * (Real.log (w i) : ℂ)).re =
      ∑ i : Fin d, (V i i).re * Real.log (w i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact hL.trans (hre.trans hR)

/-- **Exact hashing-gain identity (eq. (2))** directly on `Core.Quantum.coherentInfoN`:
for any full-support Pauli law `p`, `n ≥ 1`, and `η : DensityMatrix (2 ^ n)`,
`(ln 2) I_c(η, N^{⊗ n}) - n R_hash(p) = L_E - L_B`. -/
theorem eq_gain_core (p : Fin 4 → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let hp_nn : ∀ i, 0 ≤ p i := fun i => (hp_pos i).le
    let N := pauliQuantumChannel p hp_nn hp_sum
    let β := channelPowerApply N n η.mat
    let ε := channelPowerCompApply N n η.mat
    let L_B := relEntropyNat β (maxMixedN n).mat
    let L_E := relEntropyNat ε (Matrix.diagonal (fun idx => (prodProb p n idx : ℂ)))
    Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p = L_E - L_B := by
  intro hp_nn N β ε L_B L_E
  have hLB : L_B = -vnEntropyNat β + (n : ℝ) * Real.log 2 := by
    have hmax_diag : (maxMixedN n).mat =
        Matrix.diagonal (fun _ : Fin (2 ^ n) => ((1 / (2 ^ n : ℝ) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [maxMixedN, h]
    change relEntropyNat β (maxMixedN n).mat = _
    rw [hmax_diag, relEntropyNat_diagonal_target β (fun _ => 1 / (2 ^ n : ℝ)) (fun _ => by positivity)]
    have htrβ : ∑ i : Fin (2 ^ n), (β i i).re = 1 := by
      have h1 := channelPowerApply_trace N n η.mat
      rw [η.trace_one] at h1
      have h2 := congrArg Complex.re h1
      simpa [β, Matrix.trace, Matrix.diag, Complex.re_sum] using h2
    simp only [one_div, Real.log_inv, Real.log_pow, ← Finset.sum_mul, htrβ, one_mul]
    ring
  have hLE : L_E = -vnEntropyNat ε + (n : ℝ) * shannonEntNat p := by
    let ε4 : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ := ε
    have hLE_eq : L_E = relEntropyNat ε4 (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))) := rfl
    rw [hLE_eq, relEntropyNat_diagonal_target ε4 (prodProb p n) (prodProb_pos hp_pos n)]
    have hdiag : ∀ idx : Fin (4 ^ n), (ε4 idx idx).re = prodProb p n idx := fun idx => by
      have h1 := channelPowerCompApply_pauli_diag p hp_nn hp_sum n η idx
      change ε4 idx idx = (prodProb p n idx : ℂ) at h1
      rw [h1, Complex.ofReal_re]
    have hsum_eq : ∑ idx : Fin (4 ^ n), (ε4 idx idx).re * Real.log (prodProb p n idx) =
        ∑ idx : Fin (4 ^ n), prodProb p n idx * Real.log (prodProb p n idx) :=
      Finset.sum_congr rfl fun idx _ => by rw [hdiag idx]
    rw [hsum_eq]
    have hsh : -(∑ idx : Fin (4 ^ n), prodProb p n idx * Real.log (prodProb p n idx)) =
        (n : ℝ) * shannonEntNat p := by
      rw [← shannonEntNat_prodProb hp_nn hp_sum n]
      unfold shannonEntNat
      simp [Finset.sum_neg_distrib]
    change -vnEntropyNat ε - _ = _
    linarith
  unfold coherentInfoN hashingRate
  rw [hLE, hLB]
  unfold vnEntropyNat
  ring

/-! ### Bipartite Pauli decomposition and Hermitian contraction bound (Section III.A) -/

/-- `k`-th Pauli reference block `J_k = Tr_A((P_k ⊗ I_m) ρ)` for a bipartite state `ρ` on `2 * m`. -/
def pauliModeBlock {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (k : Fin 4) :
    Matrix (Fin m) (Fin m) ℂ :=
  partialTraceA (kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ)

theorem pauliModeBlock_zero {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pauliModeBlock ρ 0 = partialTraceA ρ := by
  unfold pauliModeBlock
  have h1 : kronMat (pauliMat 0) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    simpa [pauliMat, pauliI] using kronMat_one 2 m
  rw [h1, Matrix.one_mul]

/-- Helper: `kronMat (pauliMat k) 1` is Hermitian. -/
theorem kronMat_pauli_one_isHermitian (m : ℕ) (k : Fin 4) :
    (kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)).IsHermitian :=
  kronMat_isHermitian (pauliMat_isHermitian k) Matrix.isHermitian_one

/-- For Hermitian `ρ`, each Pauli reference block `J_k` is Hermitian. -/
theorem pauliModeBlock_isHermitian {m : ℕ} {ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hρ : ρ.IsHermitian) (k : Fin 4) :
    (pauliModeBlock ρ k).IsHermitian := by
  by_cases hm : m = 0
  · subst hm; ext i; exact Fin.elim0 i
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  ext j l
  simp only [Matrix.conjTranspose_apply, pauliModeBlock, partialTraceA, Matrix.of_apply,
    Matrix.mul_apply]
  -- Expand kronMat (pauliMat k) 1 explicitly
  have hk_entry : ∀ (a : Fin 2) (b : Fin m) (x : Fin (2 * m)),
      kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)
        ⟨a.1 * m + b.1, by nlinarith [a.2, b.2]⟩ x =
      if x.1 % m = b.1 then pauliMat k a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ else 0 := by
    intro a b x
    simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
    have hdiv : (a.1 * m + b.1) / m = a.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt b.2, zero_add]
    have hmod : (a.1 * m + b.1) % m = b.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]
    have h1 : (⟨(a.1 * m + b.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, b.2])⟩ : Fin 2) = a :=
      Fin.ext hdiv
    have h2 : (⟨(a.1 * m + b.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = b := Fin.ext hmod
    rw [h1, h2]
    by_cases hx : x.1 % m = b.1
    · have hfin : b = ⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ := Fin.ext hx.symm
      rw [if_pos hfin, if_pos hx, mul_one]
    · have hne : b ≠ ⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ := fun h => hx (congrArg Fin.val h).symm
      rw [if_neg hne, if_neg hx, mul_zero]
  have hsum_eq : ∀ (j' l' : Fin m),
      ∑ a : Fin 2, ∑ x : Fin (2 * m),
        kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)
          ⟨a.1 * m + j'.1, by nlinarith [a.2, j'.2]⟩ x *
          ρ x ⟨a.1 * m + l'.1, by nlinarith [a.2, l'.2]⟩ =
      ∑ a : Fin 2, ∑ b : Fin 2,
        pauliMat k a b * ρ ⟨b.1 * m + j'.1, by nlinarith [b.2, j'.2]⟩
          ⟨a.1 * m + l'.1, by nlinarith [a.2, l'.2]⟩ := by
    intro j' l'
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hk_entry a j', ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij'
      (fun x => ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩)
      (fun b => ⟨b.1 * m + j'.1, by nlinarith [b.2, j'.2]⟩) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro b _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j'.2]
    · intro x hx
      have hmod : x.1 % m = j'.1 := (Finset.mem_filter.mp hx).2
      ext; dsimp only; rw [← hmod, mul_comm, Nat.div_add_mod]
    · intro b _
      ext; dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j'.2, zero_add]
    · intro x hx
      have hmod : x.1 % m = j'.1 := (Finset.mem_filter.mp hx).2
      have hx_eq : x = ⟨(x.1 / m) * m + j'.1, by
        have hlt : x.1 / m < 2 := Nat.div_lt_of_lt_mul (by linarith [x.2])
        nlinarith [j'.2]⟩ := by
        ext; dsimp only; rw [← hmod, mul_comm (x.1 / m) m, Nat.div_add_mod]
      exact congrArg (fun y => pauliMat k a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ *
        ρ y ⟨a.1 * m + l'.1, by nlinarith [a.2, l'.2]⟩) hx_eq
  rw [hsum_eq l j, hsum_eq j l]
  simp only [star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hP : star (pauliMat k b a) = pauliMat k a b := by
    have := congrFun (congrFun (pauliMat_isHermitian k).eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  have hR : star (ρ ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ ⟨b.1 * m + j.1, by nlinarith [b.2, j.2]⟩) =
      ρ ⟨b.1 * m + j.1, by nlinarith [b.2, j.2]⟩ ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ := by
    have := congrFun (congrFun hρ.eq ⟨b.1 * m + j.1, by nlinarith [b.2, j.2]⟩)
      ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩
    simpa [Matrix.conjTranspose_apply] using this
  rw [hP, hR, mul_comm]

set_option maxHeartbeats 400000 in
/-- For a PSD bipartite state `ρ` on `2 * m`, both `σ + J_k` and `σ - J_k` are PSD. -/
theorem pauliModeBlock_pm_posSemidef {m : ℕ} {ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hρ : ρ.PosSemidef) (k : Fin 4) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (partialTraceA ρ + (s : ℂ) • pauliModeBlock ρ k).PosSemidef := by
  let Pk : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    kronMat (pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ)
  let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := 1 + (s : ℂ) • Pk
  have hQH : Q.IsHermitian := by
    refine Matrix.isHermitian_one.add ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (kronMat_pauli_one_isHermitian m k).eq]
  have hQ_sq : Q * Q = (2 : ℂ) • Q := by
    have hP_sq : Pk * Pk = 1 := by
      simp only [Pk]; rw [kronMat_mul, pauliMat_mul_self k, Matrix.mul_one, kronMat_one]
    have hs2 : ((s : ℂ) * (s : ℂ)) = 1 := by
      rcases hs with rfl | rfl <;> norm_num
    change (1 + (s : ℂ) • Pk) * (1 + (s : ℂ) • Pk) = (2 : ℂ) • (1 + (s : ℂ) • Pk)
    calc (1 + (s : ℂ) • Pk) * (1 + (s : ℂ) • Pk)
        = 1 + (s : ℂ) • Pk + (s : ℂ) • Pk + ((s : ℂ) * (s : ℂ)) • (Pk * Pk) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
          abel
      _ = (2 : ℂ) • (1 + (s : ℂ) • Pk) := by
          rw [hs2, hP_sq, one_smul]
          ext i j; simp; ring
  have hQρQ : (Q * ρ * Q).PosSemidef := posSemidef_conj_hermitian hQH hρ
  have hpt : partialTraceA (Q * ρ * Q) = (2 : ℂ) • (partialTraceA ρ + (s : ℂ) • pauliModeBlock ρ k) := by
    -- partialTraceA (Q * ρ * Q) = partialTraceA (Q^2 * ρ) = 2 • partialTraceA (Q * ρ)
    -- because Q = A ⊗ I_m commutes with the partial trace over the first subsystem!
    have hcomm : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        partialTraceA (X * kronMat A (1 : Matrix (Fin m) (Fin m) ℂ)) =
        partialTraceA (kronMat A (1 : Matrix (Fin m) (Fin m) ℂ) * X) := by
      intro A X
      by_cases hm : m = 0
      · subst hm; ext i; exact Fin.elim0 i
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      ext j l
      simp only [partialTraceA, Matrix.of_apply, Matrix.mul_apply]
      have hleft : ∀ (a : Fin 2) (x : Fin (2 * m)),
          kronMat A (1 : Matrix (Fin m) (Fin m) ℂ)
            ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ x =
          if x.1 % m = j.1 then A a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ else 0 := by
        intro a x
        simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
        have hdiv : (a.1 * m + j.1) / m = a.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, zero_add]
        have hmod : (a.1 * m + j.1) % m = j.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        rw [show (⟨(a.1 * m + j.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, j.2])⟩ : Fin 2) = a from Fin.ext hdiv,
            show (⟨(a.1 * m + j.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = j from Fin.ext hmod]
        by_cases hx : x.1 % m = j.1
        · have hfin : j = ⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ := Fin.ext hx.symm
          rw [if_pos hfin, if_pos hx, mul_one]
        · have hne : j ≠ ⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ := fun h => hx (congrArg Fin.val h).symm
          rw [if_neg hne, if_neg hx, mul_zero]
      have hright : ∀ (a : Fin 2) (x : Fin (2 * m)),
          kronMat A (1 : Matrix (Fin m) (Fin m) ℂ)
            x ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ =
          if x.1 % m = l.1 then A ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ a else 0 := by
        intro a x
        simp only [kronMat, Matrix.of_apply, Matrix.one_apply]
        have hdiv : (a.1 * m + l.1) / m = a.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt l.2, zero_add]
        have hmod : (a.1 * m + l.1) % m = l.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
        rw [show (⟨(a.1 * m + l.1) / m, Nat.div_lt_of_lt_mul (by nlinarith [a.2, l.2])⟩ : Fin 2) = a from Fin.ext hdiv,
            show (⟨(a.1 * m + l.1) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = l from Fin.ext hmod]
        by_cases hx : x.1 % m = l.1
        · have hfin : (⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = l := Fin.ext hx
          rw [if_pos hfin, if_pos hx, mul_one]
        · have hne : (⟨x.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ≠ l := fun h => hx (congrArg Fin.val h)
          rw [if_neg hne, if_neg hx, mul_zero]
      -- Both sides equal ∑ a : Fin 2, ∑ b : Fin 2, A a b * X (b*m+j) (a*m+l)
      have hLHS : ∑ a : Fin 2, ∑ x : Fin (2 * m),
            X ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ x *
              kronMat A (1 : Matrix (Fin m) (Fin m) ℂ) x ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ =
          ∑ a : Fin 2, ∑ b : Fin 2,
            X ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩ * A b a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hright_a : ∀ x : Fin (2 * m),
            X ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ x *
              kronMat A (1 : Matrix (Fin m) (Fin m) ℂ) x ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ =
            if x.1 % m = l.1 then
              X ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ x *
                A ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩ a
            else 0 := fun x => by rw [hright a x, mul_ite, mul_zero]
        simp_rw [hright_a]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij'
          (fun x => ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩)
          (fun b => ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.2]
        · intro x hx
          have hmod : x.1 % m = l.1 := (Finset.mem_filter.mp hx).2
          ext; dsimp only; rw [← hmod, mul_comm (x.1 / m) m, Nat.div_add_mod]
        · intro b _
          ext; dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt l.2, zero_add]
        · intro x hx
          have hmod : x.1 % m = l.1 := (Finset.mem_filter.mp hx).2
          congr 2; ext; dsimp only; rw [← hmod, mul_comm (x.1 / m) m, Nat.div_add_mod]
      have hRHS : ∑ a : Fin 2, ∑ x : Fin (2 * m),
            kronMat A (1 : Matrix (Fin m) (Fin m) ℂ) ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ x *
              X x ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ =
          ∑ a : Fin 2, ∑ b : Fin 2,
            A a b * X ⟨b.1 * m + j.1, by nlinarith [b.2, j.2]⟩ ⟨a.1 * m + l.1, by nlinarith [a.2, l.2]⟩ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp_rw [hleft a, ite_mul, zero_mul]
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij'
          (fun x => ⟨x.1 / m, Nat.div_lt_of_lt_mul (by linarith [x.2])⟩)
          (fun b => ⟨b.1 * m + j.1, by nlinarith [b.2, j.2]⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
        · intro x hx
          have hmod : x.1 % m = j.1 := (Finset.mem_filter.mp hx).2
          ext; dsimp only; rw [← hmod, mul_comm (x.1 / m) m, Nat.div_add_mod]
        · intro b _
          ext; dsimp only
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm_pos, Nat.div_eq_of_lt j.2, zero_add]
        · intro x hx
          have hmod : x.1 % m = j.1 := (Finset.mem_filter.mp hx).2
          congr 2; ext; dsimp only; rw [← hmod, mul_comm (x.1 / m) m, Nat.div_add_mod]
      rw [hLHS, hRHS, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hQ_kron : Q = kronMat (1 + (s : ℂ) • pauliMat k) (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      simp only [Q, Pk, Matrix.add_apply, Matrix.smul_apply, kronMat, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hm : m = 0
      · subst hm; exact Fin.elim0 i
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      by_cases hmod : i.1 % m = j.1 % m
      · have hfin : (⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = ⟨j.1 % m, Nat.mod_lt _ hm_pos⟩ :=
          Fin.ext hmod
        rw [if_pos hfin, mul_one, mul_one]
        by_cases hdiv : i.1 / m = j.1 / m
        · have hij : i = j := Fin.ext (by
            have h1 := Nat.div_add_mod i.1 m
            have h2 := Nat.div_add_mod j.1 m
            rw [hdiv, hmod] at h1
            linarith)
          have hdiv_fin : (⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ : Fin 2) =
              ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ := Fin.ext hdiv
          simp [hij, hdiv_fin]
        · have hij : i ≠ j := fun h => hdiv (by rw [h])
          have hdiv_fin : (⟨i.1 / m, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩ : Fin 2) ≠
              ⟨j.1 / m, Nat.div_lt_of_lt_mul (by linarith [j.2])⟩ := fun h => hdiv (congrArg Fin.val h)
          simp [hij, hdiv_fin]
      · have hfin : (⟨i.1 % m, Nat.mod_lt _ hm_pos⟩ : Fin m) ≠ ⟨j.1 % m, Nat.mod_lt _ hm_pos⟩ :=
          fun h => hmod (congrArg Fin.val h)
        have hij : i ≠ j := fun h => hmod (by rw [h])
        simp [hfin, hij]
    have hstep1 : partialTraceA (Q * ρ * Q) = partialTraceA (Q * Q * ρ) := by
      rw [hQ_kron, hcomm, ← Matrix.mul_assoc]
    rw [hstep1, hQ_sq, Matrix.smul_mul]
    ext j l
    simp only [Q, Pk, pauliModeBlock, partialTraceA, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, smul_eq_mul]
  have hpsd_2 : ((2 : ℂ) • (partialTraceA ρ + (s : ℂ) • pauliModeBlock ρ k)).PosSemidef := by
    rw [← hpt]
    exact partialTraceA_posSemidef hQρQ
  have hhalf : partialTraceA ρ + (s : ℂ) • pauliModeBlock ρ k =
      ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • (partialTraceA ρ + (s : ℂ) • pauliModeBlock ρ k)) := by
    rw [smul_smul]; norm_num
  rw [hhalf]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd_2 ⊢
  refine ⟨?_, fun x => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hpsd_2.1.eq]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
    exact mul_nonneg hc (hpsd_2.2 x)

/-- Normalized contraction matrix `K_k = σ^{-1/2} J_k σ^{-1/2}` in the eigenbasis of diagonal `σ = diag(s)`. -/
def pauliContraction {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (s : Fin m → ℝ) (k : Fin 4) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j l => (pauliModeBlock ρ k j l) / ((Real.sqrt (s j * s l) : ℝ) : ℂ)

set_option maxHeartbeats 400000 in
/-- **Dimension-independent column-norm contraction bound** (Section III.A, eq. (7)):
for any bipartite state `ρ` on `2 * m` with diagonal full-rank marginal `partialTraceA ρ = diag(s)`
(`s j > 0`), the normalized matrix `K_k = σ^{-1/2} J_k σ^{-1/2}` satisfies
`∑_j |(K_k)_{jl}|^2 ≤ 1` for every column `l`. -/
theorem pauliContraction_col_normSq_le_one {m : ℕ}
    {ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hρ : ρ.PosSemidef)
    (s : Fin m → ℝ) (hs_pos : ∀ j, 0 < s j)
    (hmarg : partialTraceA ρ = Matrix.diagonal (fun j => (s j : ℂ)))
    (k : Fin 4) (l : Fin m) :
    ∑ j : Fin m, Complex.normSq (pauliContraction ρ s k j l) ≤ 1 := by
  let K := pauliContraction ρ s k
  let Dinv : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal (fun j => (((Real.sqrt (s j))⁻¹ : ℝ) : ℂ))
  have hDinv_H : Dinv.IsHermitian := by
    ext a b; by_cases h : a = b
    · subst h; simp [Dinv]
    · simp [Dinv, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hK_eq : K = Dinv * pauliModeBlock ρ k * Dinv := by
    ext a b
    simp only [K, pauliContraction, Matrix.of_apply, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [Real.sqrt_mul (hs_pos a).le, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_inv]
    ring
  have hK_H : K.IsHermitian := by
    rw [hK_eq, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hDinv_H.eq, (pauliModeBlock_isHermitian hρ.isHermitian k).eq, Matrix.mul_assoc]
  have hDinv_marg : Dinv * partialTraceA ρ * Dinv = 1 := by
    rw [hmarg, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext a b; by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have hne : Real.sqrt (s a) ≠ 0 := (Real.sqrt_pos.mpr (hs_pos a)).ne'
      have hreal : (Real.sqrt (s a))⁻¹ * s a * (Real.sqrt (s a))⁻¹ = 1 := by
        calc (Real.sqrt (s a))⁻¹ * s a * (Real.sqrt (s a))⁻¹
            = (Real.sqrt (s a))⁻¹ * (Real.sqrt (s a) * Real.sqrt (s a)) * (Real.sqrt (s a))⁻¹ := by
              rw [Real.mul_self_sqrt (hs_pos a).le]
          _ = 1 := by field_simp [hne]
      exact_mod_cast hreal
    · simp [h]
  have hI_plus : (1 + K).PosSemidef := by
    have heq : 1 + K = Dinv * (partialTraceA ρ + ((1 : ℝ) : ℂ) • pauliModeBlock ρ k) * Dinv := by
      rw [Matrix.mul_add, Matrix.add_mul, hDinv_marg, Matrix.mul_smul, Matrix.smul_mul, ← hK_eq]
      simp
    rw [heq]
    exact posSemidef_conj_hermitian hDinv_H (pauliModeBlock_pm_posSemidef hρ k 1 (Or.inl rfl))
  have hI_minus : (1 - K).PosSemidef := by
    have heq : 1 - K = Dinv * (partialTraceA ρ + ((-1 : ℝ) : ℂ) • pauliModeBlock ρ k) * Dinv := by
      rw [Matrix.mul_add, Matrix.add_mul, hDinv_marg, Matrix.mul_smul, Matrix.smul_mul, ← hK_eq]
      simp [sub_eq_add_neg]
    rw [heq]
    exact posSemidef_conj_hermitian hDinv_H (pauliModeBlock_pm_posSemidef hρ k (-1) (Or.inr rfl))
  -- Since 1 + K ≥ 0 and 1 - K ≥ 0, (1 - K^2) = (1 - K) * (1 + K) has eigenvalues 1 - λ_i^2 ≥ 0
  let U : Matrix (Fin m) (Fin m) ℂ := hK_H.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hK_H.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hK_H.eigenvectorUnitary.2
  have hK_eig : ∀ i, |hK_H.eigenvalues i| ≤ 1 := by
    intro i
    let v : Fin m → ℂ := fun j => U j i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have := congrFun (congrFun hU'U i) i
      simpa [v, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply] using this
    have hKv : K.mulVec v = (hK_H.eigenvalues i : ℂ) • v := by
      have h := hK_H.mulVec_eigenvectorBasis i
      simpa [v, U, Matrix.IsHermitian.eigenvectorUnitary_apply] using h
    have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hI_plus).2 v
    have hm := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hI_minus).2 v
    have h1 : star v ⬝ᵥ (1 + K).mulVec v = ((1 + hK_H.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hKv, dotProduct_smul, hv_norm]; simp
    have h2 : star v ⬝ᵥ (1 - K).mulVec v = ((1 - hK_H.eigenvalues i : ℝ) : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hKv, dotProduct_smul, hv_norm]; simp
    rw [h1] at hp; rw [h2] at hm
    have hp_re := (Complex.le_def.mp hp).1
    have hm_re := (Complex.le_def.mp hm).1
    simp only [Complex.zero_re, Complex.ofReal_re] at hp_re hm_re
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hI_sub_Ksq : (1 - K * K).PosSemidef := by
    have hKspec : K = U * Matrix.diagonal (fun i => (hK_H.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hK_H.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hKsq : K * K = U * Matrix.diagonal (fun i => ((hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      let D := Matrix.diagonal (fun i => (hK_H.eigenvalues i : ℂ))
      have hDD : D * D = Matrix.diagonal (fun i => ((hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
        change Matrix.diagonal (fun i => (hK_H.eigenvalues i : ℂ)) *
          Matrix.diagonal (fun i => (hK_H.eigenvalues i : ℂ)) = _
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i; simp [sq]
      have hKK : K * K = (U * D * Uᴴ) * (U * D * Uᴴ) := congrArg₂ (· * ·) hKspec hKspec
      calc K * K = (U * D * Uᴴ) * (U * D * Uᴴ) := hKK
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by rw [hDD]
    have h1_sub : 1 - K * K =
        U * Matrix.diagonal (fun i => ((1 - hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
      rw [hKsq]
      let D2 := Matrix.diagonal (fun i => ((hK_H.eigenvalues i ^ 2 : ℝ) : ℂ))
      have h1D : (1 : Matrix (Fin m) (Fin m) ℂ) - D2 =
          Matrix.diagonal (fun i => ((1 - hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) := by
        ext a b; by_cases h : a = b
        · subst h; simp [D2]
        · simp [D2, h]
      calc 1 - U * D2 * Uᴴ = U * 1 * Uᴴ - U * D2 * Uᴴ := by rw [Matrix.mul_one, hUU]
        _ = U * (1 - D2) * Uᴴ := by rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = U * Matrix.diagonal (fun i => ((1 - hK_H.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by rw [h1D]
    rw [h1_sub]
    have hdiag_psd : (Matrix.diagonal (fun i => ((1 - hK_H.eigenvalues i ^ 2 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.le_def]
      refine ⟨?_, by rw [Complex.zero_im, Complex.ofReal_im]⟩
      simp only [Complex.zero_re, Complex.ofReal_re, sub_nonneg]
      have h := hK_eig i
      rw [abs_le] at h
      nlinarith
    exact hdiag_psd.mul_mul_conjTranspose_same U
  -- Evaluate ⟨e_l, (1 - K^2) e_l⟩ ≥ 0
  have hvec := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hI_sub_Ksq).2 (Pi.single l 1)
  have hdot : star (Pi.single l (1 : ℂ)) ⬝ᵥ (1 - K * K).mulVec (Pi.single l 1) = (1 - K * K) l l := by
    simp [Matrix.mulVec_single]
  rw [hdot] at hvec
  have hre := (Complex.le_def.mp hvec).1
  have hKsq_ll : ((K * K) l l).re = ∑ j : Fin m, Complex.normSq (K j l) := by
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlj : K l j = star (K j l) := by
      have := congrFun (congrFun hK_H.eq l) j
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hlj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.zero_re, Complex.sub_re,
    Complex.one_re, hKsq_ll] at hre
  linarith

/-! ### Theorem 1 directly on `Core.Quantum.quantumCapacity` -/

/-- **Theorem 1** (`thm:bound`) directly on `Core.Quantum.coherentInfoRegN` and
`Core.Quantum.quantumCapacity`: for any qubit Pauli channel `N = pauliQuantumChannel p`
with `p` full-support, if every `n`-qubit input satisfies the telescoping gain bound
`G + q^2 L_B ≤ n U` (Lemma 1 + local Theorem 1) with `L_B ≥ 0`, then
`0 ≤ (ln 2) Q_n(N) - R_hash(p) ≤ (ln 2) Q(N) - R_hash(p) ≤ U`. -/
theorem theorem1_quantumCapacity_core (p : Fin 4 → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (U : ℝ)
    (hblock : ∀ (n : ℕ), 0 < n → ∀ (η : DensityMatrix (2 ^ n)),
      Real.log 2 * coherentInfoN (pauliQuantumChannel p (fun i => (hp_pos i).le) hp_sum) n η -
        (n : ℝ) * hashingRate p ≤ (n : ℝ) * U)
    (n : ℕ) (hn : 0 < n) :
    let N := pauliQuantumChannel p (fun i => (hp_pos i).le) hp_sum
    0 ≤ Real.log 2 * coherentInfoRegN N n - hashingRate p ∧
    Real.log 2 * coherentInfoRegN N n - hashingRate p ≤
      Real.log 2 * quantumCapacity N - hashingRate p ∧
    Real.log 2 * quantumCapacity N - hashingRate p ≤ U := by
  intro N
  have hp_nn : ∀ i, 0 ≤ p i := fun i => (hp_pos i).le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQn_ge : ∀ m, 0 < m → hashingRate p ≤ Real.log 2 * coherentInfoRegN N m :=
    fun m hm => hashingRate_le_coherentInfoRegN p hp_nn hp_sum m hm
  have hQn_le : ∀ m, 0 < m → Real.log 2 * coherentInfoRegN N m - hashingRate p ≤ U := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hne : ({ r : ℝ | ∃ ρ : DensityMatrix (2 ^ m), r = coherentInfoN N m ρ / (m : ℝ) }).Nonempty :=
      ⟨coherentInfoN N m (maxMixedN m) / (m : ℝ), maxMixedN m, rfl⟩
    have hcs : coherentInfoRegN N m ≤ (hashingRate p + U) / Real.log 2 := by
      refine csSup_le hne ?_
      rintro r ⟨ρ, rfl⟩
      rw [le_div_iff₀ hlog2, div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      have hb := hblock m hm ρ
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcs hlog2.le
    rw [mul_div_cancel₀ _ hlog2.ne'] at hmul
    linarith
  have hQ_eq : Real.log 2 * quantumCapacity N =
      sSup { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m } := by
    unfold quantumCapacity
    have hbdd : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = coherentInfoRegN N m } := by
      refine ⟨(hashingRate p + U) / Real.log 2, ?_⟩
      rintro r ⟨m, hm, rfl⟩
      rw [le_div_iff₀ hlog2]
      linarith [hQn_le m hm]
    have hne : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = coherentInfoRegN N m }).Nonempty :=
      ⟨coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩
    have hbdd' : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m } := by
      refine ⟨hashingRate p + U, ?_⟩
      rintro r ⟨m, hm, rfl⟩
      linarith [hQn_le m hm]
    have hne' : ({ r : ℝ | ∃ m : ℕ, 0 < m ∧ r = Real.log 2 * coherentInfoRegN N m }).Nonempty :=
      ⟨Real.log 2 * coherentInfoRegN N 1, 1, Nat.one_pos, rfl⟩
    apply le_antisymm
    · rw [← le_div_iff₀' hlog2]
      refine csSup_le hne ?_
      rintro r ⟨m, hm, rfl⟩
      rw [le_div_iff₀' hlog2]
      exact le_csSup hbdd' ⟨m, hm, rfl⟩
    · refine csSup_le hne' ?_
      rintro r ⟨m, hm, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨m, hm, rfl⟩) hlog2.le
  exact theorem1_capacity_bound (fun m => Real.log 2 * coherentInfoRegN N m)
    (Real.log 2 * quantumCapacity N) hQn_ge hQn_le hQ_eq n hn

end

end InfoTheory.PaperProofs.PauliHashingGap
