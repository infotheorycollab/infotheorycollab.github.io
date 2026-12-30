import InfoTheory.PaperProofs.PauliHashingGapSupport.Lemma1Channels

/-!
# Hybrid Channel Outputs, Lemma 1 for Actual Channels, and Theorem 1 Capacity

Closes Handover Items 5 and 7:
- `eq_gain_core_general`: extends eq. (2) (`ln 2 * coherentInfoN N n η - n * R_hash = L_E - L_B`)
  to arbitrary Pauli laws `p` with `∀ i, 0 ≤ p i` (including vanishing components `p i = 0`).
- `pauliCompChannel`: realizes `pauliE p` as a `QuantumChannel 2 4`.
- `hybridChannelOut`, `hybridMidState`, and **Lemma 1 for channels** (`lemma1_channels`):
  from any one-site bound `localDivE p m ρ - (1 - γ) * localDivB p m ρ ≤ U` (`γ ≥ 0`) and
  `PartialTraceDPI`, proves `G + γ * L_B ≤ n * U` for every `n > 0` and `η : DensityMatrix (2 ^ n)`.
- **Theorem 1 block and capacity bounds** (`theorem1_block_bb84_actual`,
  `theorem1_block_genPauli_actual`, `theorem1_quantumCapacity_bb84_actual`,
  `theorem1_quantumCapacity_genPauli_actual`): removes `hblock` and allows vanishing components.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Eq. (2) for arbitrary Pauli laws (including vanishing components) -/

/-- Linear trace formula for `relEntropyNat` against any diagonal matrix `diag(f)` (no positivity
assumption on `f`; uses `0 * log 0 = 0`). -/
theorem relEntropyNat_diag_general {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (f : Fin d → ℝ) :
    relEntropyNat A (Matrix.diagonal (fun i => (f i : ℂ))) =
      -vnEntropyNat A - ∑ i : Fin d, (A i i).re * Real.log (f i) := by
  have hD : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
  unfold relEntropyNat
  rw [dite_eq_left hD]
  congr 1
  let U : Matrix (Fin d) (Fin d) ℂ := hD.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
  have hspec : Matrix.diagonal (fun i => (f i : ℂ)) =
      U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
    have h := hD.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  have hinter : Matrix.diagonal (fun i => (f i : ℂ)) * U =
      U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
    calc Matrix.diagonal (fun i => (f i : ℂ)) * U
        = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
          conv_lhs => rw [hspec]
          rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
  have hU_zero : ∀ i j : Fin d, f i ≠ hD.eigenvalues j → U i j = 0 := by
    intro i j hne
    have hij := congrFun (congrFun hinter i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    have hsub : ((f i : ℂ) - (hD.eigenvalues j : ℂ)) * U i j = 0 := by linear_combination hij
    have hneC : (f i : ℂ) - (hD.eigenvalues j : ℂ) ≠ 0 := fun h =>
      hne (Complex.ofReal_injective (sub_eq_zero.mp h))
    exact (mul_eq_zero.mp hsub).resolve_left hneC
  have hinter_log : Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U =
      U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)) := by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : f i = hD.eigenvalues j
    · rw [h]; ring
    · simp [hU_zero i j h]
  have htr : ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace =
      (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by
    calc ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace
        = (Uᴴ * A * (U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Uᴴ * A * (Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U)).trace := by
          rw [← hinter_log]
      _ = ((Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))) * U).trace := by
          simp only [Matrix.mul_assoc]
      _ = (U * (Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((U * Uᴴ) * (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by rw [hUU, Matrix.one_mul]
  have hre := congrArg Complex.re htr
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum] at hre
  have hconv : ∀ (B : Matrix (Fin d) (Fin d) ℂ) (g : Fin d → ℝ),
      (∑ i : Fin d, (B i i * (g i : ℂ)).re) = ∑ i : Fin d, (B i i).re * g i := fun B g =>
    Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
  rw [hconv, hconv] at hre
  exact hre

/-- **Eq. (2) for arbitrary Pauli laws (including vanishing components)**:
for any `p : Fin 4 → ℝ` with `∀ i, 0 ≤ p i` and `∑ i, p i = 1`, any `n : ℕ`, and any
`η : DensityMatrix (2 ^ n)`,
`ln 2 * coherentInfoN N n η - n * hashingRate p = L_E - L_B`. -/
theorem eq_gain_core_general (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (η : DensityMatrix (2 ^ n)) :
    let N := pauliQuantumChannel p hp_nn hp_sum
    let β := channelPowerApply N n η.mat
    let ε := channelPowerCompApply N n η.mat
    let L_B := relEntropyNat β (maxMixedN n).mat
    let L_E := relEntropyNat ε (Matrix.diagonal (fun idx => (prodProb p n idx : ℂ)))
    Real.log 2 * coherentInfoN N n η - (n : ℝ) * hashingRate p = L_E - L_B := by
  intro N β ε L_B L_E
  have hLB : L_B = -vnEntropyNat β + (n : ℝ) * Real.log 2 := by
    have hmax_diag : (maxMixedN n).mat =
        Matrix.diagonal (fun _ : Fin (2 ^ n) => ((1 / (2 ^ n : ℝ) : ℝ) : ℂ)) := by
      ext i j; by_cases h : i = j <;> simp [maxMixedN, h]
    change relEntropyNat β (maxMixedN n).mat = _
    rw [hmax_diag, relEntropyNat_diag_general]
    have htrβ : ∑ i : Fin (2 ^ n), (β i i).re = 1 := by
      have h1 := channelPowerApply_trace N n η.mat
      rw [η.trace_one] at h1
      have h2 := congrArg Complex.re h1
      simpa [β, Matrix.trace, Matrix.diag, Complex.re_sum] using h2
    simp only [one_div, Real.log_inv, Real.log_pow, ← Finset.sum_mul, htrβ, one_mul]
    ring
  have hLE : L_E = -vnEntropyNat ε + (n : ℝ) * shannonEntNat p := by
    let ε4 : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ := ε
    change relEntropyNat ε4 (Matrix.diagonal (fun idx : Fin (4 ^ n) => (prodProb p n idx : ℂ))) = _
    rw [relEntropyNat_diag_general]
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

/-! ### Complementary channel `pauliCompChannel` and single-site channel actions -/

/-- Complementary Pauli channel `E` realized as a `QuantumChannel 2 4` with 2 Kraus operators
`(K_a)_{i, v} = √(p_i) (P_i)_{a, v}`. -/
def pauliCompChannel (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) : QuantumChannel 2 4 where
  numKraus := 2
  kraus := fun a => Matrix.of fun i v => ((Real.sqrt (p i) : ℝ) : ℂ) * pauliMat i a v
  tracePreserving := by
    ext u v
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      map_mul, Complex.star_def, Complex.conj_ofReal, Matrix.one_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ i : Fin 4,
        ∑ a : Fin 2, ((Real.sqrt (p i) : ℝ) : ℂ) * (starRingEnd ℂ) (pauliMat i a u) *
          (((Real.sqrt (p i) : ℝ) : ℂ) * pauliMat i a v) =
        (p i : ℂ) * (if u = v then 1 else 0) := by
      intro i
      have hP : ∀ a : Fin 2, (starRingEnd ℂ) (pauliMat i a u) = pauliMat i u a := by
        intro a
        have := congrFun (congrFun (pauliMat_isHermitian i).eq u) a
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
      have hsq : ((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ) = (p i : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]
      have h1 : ∀ a : Fin 2,
          ((Real.sqrt (p i) : ℝ) : ℂ) * (starRingEnd ℂ) (pauliMat i a u) *
            (((Real.sqrt (p i) : ℝ) : ℂ) * pauliMat i a v) =
          (p i : ℂ) * (pauliMat i u a * pauliMat i a v) := by
        intro a; rw [hP a]; calc _ = (((Real.sqrt (p i) : ℝ) : ℂ) * ((Real.sqrt (p i) : ℝ) : ℂ)) *
            (pauliMat i u a * pauliMat i a v) := by ring
          _ = _ := by rw [hsq]
      simp_rw [h1, ← Finset.mul_sum, ← Matrix.mul_apply, pauliMat_mul_self, Matrix.one_apply]
    simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one, one_mul]

/-- Apply a `QuantumChannel d₁ d₂` to the FIRST tensor factor of `d₁ * m` (i.e. `N ⊗ id_m`). -/
def channelLeftExt {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (m : ℕ)
    (ρ : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ) : Matrix (Fin (d₂ * m)) (Fin (d₂ * m)) ℂ :=
  ∑ a : Fin N.numKraus,
    kronMat (N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
    (kronMat (N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ

/-- Apply a `QuantumChannel d₁ d₂` to the SECOND tensor factor of `m * d₁` (i.e. `id_m ⊗ N`). -/
def channelRightExt {d₁ d₂ : ℕ} (m : ℕ) (N : QuantumChannel d₁ d₂)
    (ρ : Matrix (Fin (m * d₁)) (Fin (m * d₁)) ℂ) : Matrix (Fin (m * d₂)) (Fin (m * d₂)) ℂ :=
  ∑ a : Fin N.numKraus,
    kronMat (1 : Matrix (Fin m) (Fin m) ℂ) (N.kraus a) * ρ *
    (kronMat (1 : Matrix (Fin m) (Fin m) ℂ) (N.kraus a))ᴴ

theorem channelLeftExt_posSemidef {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (m : ℕ)
    {ρ : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ} (hρ : ρ.PosSemidef) :
    (channelLeftExt N m ρ).PosSemidef := by
  unfold channelLeftExt
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · -- Sum of Hermitian matrices is Hermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.isHermitian.eq, Matrix.mul_assoc]
  · simp only [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_nonneg fun a _ => ?_
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hρ.mul_mul_conjTranspose_same _)).2 x

theorem channelLeftExt_trace {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (m : ℕ)
    (ρ : Matrix (Fin (d₁ * m)) (Fin (d₁ * m)) ℂ) :
    (channelLeftExt N m ρ).trace = ρ.trace := by
  unfold channelLeftExt
  rw [Matrix.trace_sum]
  have h1 : ∀ a : Fin N.numKraus,
      (kronMat (N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ) * ρ *
        (kronMat (N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ).trace =
      ((kronMat ((N.kraus a)ᴴ * N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ)) * ρ).trace := by
    intro a
    rw [Matrix.trace_mul_cycle, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul,
      Matrix.one_mul]
  simp_rw [h1, ← Matrix.trace_sum, ← Finset.sum_mul]
  have hsum : ∑ a : Fin N.numKraus,
      kronMat ((N.kraus a)ᴴ * N.kraus a) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by
    rw [← kronMat_one d₁ m, ← N.tracePreserving]
    ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
  rw [hsum, Matrix.one_mul]

/-- `channelLeftExt (pauliQuantumChannel p) m` equals `pauliBExt p m`. -/
theorem channelLeftExt_pauliB (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (m : ℕ) (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    channelLeftExt (pauliQuantumChannel p hp_nn hp_sum) m ρ = pauliBExt p m ρ := by
  unfold channelLeftExt pauliBExt pauliQuantumChannel
  dsimp only
  refine Finset.sum_congr rfl fun i _ => ?_
  have hK : kronMat (((Real.sqrt (p i) : ℝ) : ℂ) • pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) =
      ((Real.sqrt (p i) : ℝ) : ℂ) • kronMat (pauliMat i) (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext r c; simp [kronMat]; ring
  rw [hK, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (kronMat_pauli_one_isHermitian m i).eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp_nn i)]

/-- `channelLeftExt (pauliCompChannel p) m` equals `pauliEExt p m`. -/
theorem channelLeftExt_pauliE (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) {m : ℕ} (hm : 0 < m)
    (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    channelLeftExt (pauliCompChannel p hp_nn hp_sum) m ρ = pauliEExt p m ρ := by
  ext r c
  let ri : Fin 4 := ⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
  let ci : Fin 4 := ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩
  let ra : Fin m := ⟨r.1 % m, Nat.mod_lt _ hm⟩
  let cb : Fin m := ⟨c.1 % m, Nat.mod_lt _ hm⟩
  have hdivmod2 : ∀ (u : Fin 2) (a : Fin m), (u.1 * m + a.1) / m = u.1 ∧ (u.1 * m + a.1) % m = a.1 := by
    intro u a
    exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt a.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]⟩
  let e2 : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  have hreidx2 : ∀ f : Fin (2 * m) → ℂ,
      ∑ idx : Fin (2 * m), f idx =
      ∑ u : Fin 2, ∑ a : Fin m, f ⟨u.1 * m + a.1, by nlinarith [u.2, a.2]⟩ := by
    intro f; rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => ?_
    congr 1; ext; simp [e2, finProdFinEquiv]; ring
  simp only [channelLeftExt, pauliCompChannel, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, Matrix.one_apply, map_mul,
    Complex.star_def, Complex.conj_ofReal]
  have hterm : ∀ a : Fin 2,
      ∑ y : Fin (2 * m),
        (∑ x : Fin (2 * m),
          (((Real.sqrt (p ri) : ℝ) : ℂ) * pauliMat ri a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
            (if ra = ⟨x.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) * ρ x y) *
        (((Real.sqrt (p ci) : ℝ) : ℂ) * (starRingEnd ℂ) (pauliMat ci a ⟨y.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩) *
          (if cb = ⟨y.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) =
      ((Real.sqrt (p ri * p ci) : ℝ) : ℂ) *
        ∑ u : Fin 2, ∑ v : Fin 2,
          (pauliMat ci u a * pauliMat ri a v) *
            ρ ⟨v.1 * m + ra.1, by nlinarith [v.2, ra.2]⟩ ⟨u.1 * m + cb.1, by nlinarith [u.2, cb.2]⟩ := by
    intro a
    rw [hreidx2]
    have hy : ∀ u : Fin 2,
        ∑ b : Fin m,
          (∑ x : Fin (2 * m),
            (((Real.sqrt (p ri) : ℝ) : ℂ) * pauliMat ri a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
              (if ra = ⟨x.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) *
              ρ x ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩) *
          (((Real.sqrt (p ci) : ℝ) : ℂ) * (starRingEnd ℂ) (pauliMat ci a u) *
            (if cb = b then (1 : ℂ) else 0)) =
        ∑ v : Fin 2,
          ((Real.sqrt (p ri * p ci) : ℝ) : ℂ) * (pauliMat ci u a * pauliMat ri a v) *
            ρ ⟨v.1 * m + ra.1, by nlinarith [v.2, ra.2]⟩ ⟨u.1 * m + cb.1, by nlinarith [u.2, cb.2]⟩ := by
      intro u
      rw [Finset.sum_eq_single cb]
      · simp only [↓reduceIte, mul_one]
        rw [hreidx2, Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single ra]
        · simp only [(hdivmod2 _ _).1, (hdivmod2 _ _).2, ↓reduceIte, mul_one]
          have hPci : (starRingEnd ℂ) (pauliMat ci a u) = pauliMat ci u a := by
            have := congrFun (congrFun (pauliMat_isHermitian ci).eq u) a
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
          rw [hPci, Real.sqrt_mul (hp_nn ri), Complex.ofReal_mul]; ring
        · intro x _ hx; simp [(hdivmod2 v x).2, Ne.symm hx]
        · intro h; exact absurd (Finset.mem_univ ra) h
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ cb) h
    have hsimp : ∀ u : Fin 2,
        ∑ b : Fin m,
          (∑ x : Fin (2 * m),
            (((Real.sqrt (p ri) : ℝ) : ℂ) * pauliMat ri a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
              (if ra = ⟨x.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) *
              ρ x ⟨u.1 * m + b.1, by nlinarith [u.2, b.2]⟩) *
          (((Real.sqrt (p ci) : ℝ) : ℂ) *
            (starRingEnd ℂ) (pauliMat ci a ⟨(u.1 * m + b.1) / m,
              Nat.div_lt_of_lt_mul (by nlinarith [u.2, b.2])⟩) *
            (if cb = ⟨(u.1 * m + b.1) % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) =
        ∑ v : Fin 2,
          ((Real.sqrt (p ri * p ci) : ℝ) : ℂ) * (pauliMat ci u a * pauliMat ri a v) *
            ρ ⟨v.1 * m + ra.1, by nlinarith [v.2, ra.2]⟩ ⟨u.1 * m + cb.1, by nlinarith [u.2, cb.2]⟩ := by
      intro u
      have h1 : ∀ b : Fin m, (⟨(u.1 * m + b.1) / m,
          Nat.div_lt_of_lt_mul (by nlinarith [u.2, b.2])⟩ : Fin 2) = u :=
        fun b => Fin.ext (hdivmod2 u b).1
      have h2 : ∀ b : Fin m, (⟨(u.1 * m + b.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = b :=
        fun b => Fin.ext (hdivmod2 u b).2
      simp_rw [h1, h2]; exact hy u
    simp_rw [hsimp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hsum_eq : ∑ a : Fin 2,
      ∑ y : Fin (2 * m),
        (∑ x : Fin (2 * m),
          (((Real.sqrt (p ri) : ℝ) : ℂ) * pauliMat ri a ⟨x.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ *
            (if ra = ⟨x.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) * ρ x y) *
        (((Real.sqrt (p ci) : ℝ) : ℂ) *
          (starRingEnd ℂ) (pauliMat ci a ⟨y.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩) *
          (if cb = ⟨y.1 % m, Nat.mod_lt _ hm⟩ then (1 : ℂ) else 0)) =
      pauliEExt p m ρ r c := by
    simp_rw [hterm, ← Finset.mul_sum]
    unfold pauliEExt; simp only [Matrix.of_apply]
    apply congrArg (((Real.sqrt (p ri * p ci) : ℝ) : ℂ) * ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
  rw [← hsum_eq]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [apply_ite (starRingEnd ℂ), map_one, map_zero, ri, ci, ra, cb]

end

end InfoTheory.PaperProofs.PauliHashingGap
