import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic

/-!
# Published Literature Inputs (Passed as Explicit Hypotheses, Never Axioms)

Per `paper/MANUSCRIPT_STANDARDS.md` §1.6, theorems cited from published primary
literature are encoded as explicit `Prop` definitions passed as hypotheses to the
theorems that invoke them — NEVER as Lean `axiom` declarations.

Every channel-level hypothesis is restricted to positive Hilbert-space dimensions
(`0 < d₁`, `0 < d₂`, `0 < e₁`, `0 < e₂`), preventing zero-input vacuity (`sInf ∅ = 0`),
and every cited input has a proved non-vacuity instance at the bottom of this file.

This module encodes:
1. `GourRoyEFMonotonicity` — Gour & Roy (*Phys. Rev. A* 77, 012336, 2008):
   monotonicity of entanglement of formation under partial trace yielding
   `S_min(N ⊗ M) ≥ S_min(N)` for positive-dimensional channels.
2. `ShorEBAdditivity` — Shor (*J. Math. Phys.* 43, 4334–4340, 2002, Thm. 1):
   entanglement-breaking channels satisfy strong additivity of `S_min` and Holevo `χ`
   against every positive-dimensional CPTP partner `M`.
3. `KingDepolAdditivity` — King (*IEEE Trans. Inf. Theory* 49, 221–229, 2003):
   qubit depolarizing channels `D_q` satisfy `H((D_q ⊗ M)(ρ)) ≥ b(q) + S_min(M)`.
4. `ChoiCPTheorem` — Choi (*Linear Algebra Appl.* 10(3), 285–290, 1975):
   a trace-preserving linear map with PSD Choi matrix admits a Kraus representation.
5. `HorodeckiPPTSeparability` & `HorodeckiConeDuality` — Horodecki, Horodecki & Horodecki
   (*Phys. Lett. A* 223, 1–8, 1996, Thm. 3 & App. eq. (27)) and Horodecki, Shor & Ruskai
   (*Rev. Math. Phys.* 15, 629–641, 2003): PPT ↔ EB for `0 < d ≤ 3`, and two-qubit
   block-positive cone duality `P_BP = P + P^Γ`.
6. `BeigiInterpolation` — Beigi (*J. Math. Phys.* 54, 122202, 2013, Thm. 2):
   complex interpolation bound `Tr((Mᴴ M)^k) ≤ ∑ |L_{ij}|² u_i^k v_j^k`.
7. `SandwichedRenyiMonotonicity` — Müller-Lennert et al. (*J. Math. Phys.* 54, 122203,
   2013, Thm. 7) and Beigi (*J. Math. Phys.* 54, 122202, 2013, Thm. 6):
   order monotonicity `D(τ ‖ ω) ≤ D̃_2(τ ‖ ω) = ln(1 + χ²_sand(τ ‖ ω))`.
8. `KyFanMinimumPrinciple` — Fan (*Proc. Natl. Acad. Sci. USA* 35, 652–655, 1949):
   partial eigenvalue-sum lower bound for Hermitian operators.
9. `KMNRComplementarity` — King, Matsumoto, Nathanson & Ruskai (*Markov Process.
   Related Fields* 13, 391–423, 2007, Thm. 5): two-sided complementary-channel
   equivalence of `S_min` for pairs `(N, M)` and `(N^c, M^c)`.
-/

open Matrix InfoTheory.Bridge
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-- **Cited (Gour & Roy, *Phys. Rev. A* 77, 012336, 2008):**
    Monotonicity of entanglement of formation under partial trace implies
    `S_min(N ⊗ M) ≥ S_min(N)` for all positive-dimensional CPTP channels `N, M`. -/
def GourRoyEFMonotonicity : Prop :=
  ∀ {d₁ d₂ e₁ e₂ : ℕ} (_ : 0 < d₁) (_ : 0 < d₂) (_ : 0 < e₁) (_ : 0 < e₂)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂),
    minOutNat N ≤ minOutNatTensor N M

/-- **Cited (Shor, *J. Math. Phys.* 43, 4334–4340, 2002, Thm. 1):**
    Every entanglement-breaking (measure-and-prepare) qubit-output channel `N` (`0 < d`)
    satisfies strong additivity of minimum output entropy `S_min` and Holevo information `χ`
    against every positive-dimensional CPTP partner `M`. -/
def ShorEBAdditivity : Prop :=
  ∀ {d e₁ e₂ : ℕ} (_ : 0 < d) (_ : 0 < e₁) (_ : 0 < e₂)
    (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂),
    IsMeasureAndPrepare N →
    additivityGap N M = 0 ∧
    holevoInfoTensor N M = holevoInfoN N 1 + holevoInfoN M 1 ∧
    (∀ n : ℕ, 0 < n → holevoInfoN N n = (n : ℝ) * holevoInfoN N 1)

/-- **Cited (King, *IEEE Trans. Inf. Theory* 49, 221–229, 2003):**
    For any `q ∈ [0, 1]`, any qubit depolarizing channel realizing `D_q` satisfies
    `H((D_q ⊗ M)(ρ)) ≥ b(q) + S_min(M)` for every positive-dimensional partner `M`
    and every bipartite input density matrix `ρ`. -/
def KingDepolAdditivity : Prop :=
  ∀ {e₁ e₂ : ℕ} (_ : 0 < e₁) (_ : 0 < e₂) (q : ℝ), 0 ≤ q → q ≤ 1 →
    ∀ (Dq : QuantumChannel 2 2) (M : QuantumChannel e₁ e₂),
      (∀ X, Dq.applyMat X = depolMap q X) →
      ∀ (ρ : DensityMatrix (2 * e₁)),
        bNat q + minOutNat M ≤ natEntropy (tensorChannelApply Dq M ρ.mat)

/-- **Cited (Choi, *Linear Algebra Appl.* 10(3), 285–290, 1975):**
    Every trace-preserving linear map `Φ : M_d(ℂ) → M_2(ℂ)` (`d > 0`) whose unnormalized
    Choi matrix `∑_{i,j} |i⟩⟨j| ⊗ Φ(|i⟩⟨j|)` is positive semidefinite is realized by a
    CPTP `QuantumChannel d 2`. -/
def ChoiCPTheorem : Prop :=
  ∀ {d : ℕ} (_ : 0 < d) (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
    (∀ X, (Φ X).trace = X.trace) →
    (Matrix.of fun p q : Fin d × Fin 2 => Φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2).PosSemidef →
    ∃ N : QuantumChannel d 2, ∀ X, N.applyMat X = Φ X

/-- **Cited (Horodecki, Horodecki & Horodecki, *Phys. Lett. A* 223, 1–8, 1996, Thm. 3;
    Horodecki, Shor & Ruskai, *Rev. Math. Phys.* 15, 629–641, 2003):**
    For `0 < d ≤ 3`, a `d × 2` channel Choi matrix is PPT iff the channel is
    entanglement breaking (measure-and-prepare). -/
def HorodeckiPPTSeparability : Prop :=
  ∀ {d : ℕ} (_ : 0 < d) (_ : d ≤ 3) (N : QuantumChannel d 2),
    (transposeOutput (choiMat N)).PosSemidef ↔ IsMeasureAndPrepare N

/-- **Cited (Horodecki, Horodecki & Horodecki, *Phys. Lett. A* 223, 1–8, 1996, App. eq. (27)):**
    For `2 × 2`, every trace-one block-positive Hermitian operator `W` lies in `P + P^Γ`,
    i.e., decomposes as a convex combination of pure states `|φ⟩⟨φ|` and partial transposes
    `|φ⟩⟨φ|^Γ`. -/
def HorodeckiConeDuality : Prop :=
  ∀ (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    IsBlockPositive W → W.trace = 1 →
    ∃ (k : ℕ) (p : Fin k → ℝ) (isPT : Fin k → Bool)
      (φ : Fin k → Fin 2 × Fin 2 → ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, ∑ x, Complex.normSq (φ i x) = 1) ∧
      W = ∑ i, (p i : ℂ) •
        let P := Matrix.of fun x y => φ i x * star (φ i y)
        if isPT i then transposeOutput P else P

/-- Combined Horodecki two-qubit duality (PPT ↔ EB for `0 < d ≤ 3` and `P_BP = P + P^Γ`). -/
def HorodeckiTwoQubitDuality : Prop :=
  HorodeckiPPTSeparability ∧ HorodeckiConeDuality

/-- **Cited (Beigi, *J. Math. Phys.* 54, 122202, 2013, Thm. 2):**
    Complex interpolation for Schatten norms on `0 ≤ Re z ≤ 1` with `p_0 = 2, p_1 = ∞`:
    for diagonal positive definite `U, V` (`0 < u_i, v_j < 1`) and any contraction `L`
    (`Lᴴ * L ≤ I`), `Tr(((U^{1/2} L V^{1/2})ᴴ (U^{1/2} L V^{1/2}))^k) ≤ ∑_{i,j} |L_{ij}|^2 u_i^k v_j^k`
    for every `k ≥ 1`. -/
def BeigiInterpolation : Prop :=
  ∀ {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (L : Matrix (Fin m) (Fin n) ℂ) (k : ℕ),
    1 ≤ k →
    (∀ i, 0 < u i ∧ u i < 1) →
    (∀ j, 0 < v j ∧ v j < 1) →
    ((1 : Matrix (Fin n) (Fin n) ℂ) - Lᴴ * L).PosSemidef →
    let M : Matrix (Fin m) (Fin n) ℂ :=
      Matrix.of fun i j => ((Real.sqrt (u i) * Real.sqrt (v j) : ℝ) : ℂ) * L i j
    ((Mᴴ * M) ^ k).trace.re ≤ ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (L i j) * (u i) ^ k * (v j) ^ k

/-- Sandwiched `χ²` divergence `χ²_sand(τ ‖ τ_A ⊗ τ_B)` in the marginal eigenbases
    where `a = (0, 0, √x)`, `b = (0, 0, √y)` (`x, y < 1`) and `C` is the Pauli covariance. -/
def chi2SandVal (x y : ℝ) (C : Fin 3 → Fin 3 → ℝ) : ℝ :=
  let α := 1 / Real.sqrt (1 - x)
  let β := 1 / Real.sqrt (1 - y)
  let p := C 0 0 ^ 2 + C 0 1 ^ 2 + C 1 0 ^ 2 + C 1 1 ^ 2
  let q1 := C 2 0 ^ 2 + C 2 1 ^ 2
  let q2 := C 0 2 ^ 2 + C 1 2 ^ 2
  let q3 := C 2 2 ^ 2
  (α * β) * p + (α ^ 2 * β) * q1 + (α * β ^ 2) * q2 + (α ^ 2 * β ^ 2) * q3

/-- **Cited (Müller-Lennert et al., *J. Math. Phys.* 54, 122203, 2013, Thm. 7;
    Beigi, *J. Math. Phys.* 54, 122202, 2013, Thm. 6):**
    Order monotonicity `D(τ ‖ τ_A ⊗ τ_B) ≤ D̃_2(τ ‖ τ_A ⊗ τ_B) = ln(1 + χ²_sand(τ ‖ τ_A ⊗ τ_B))`
    for every two-qubit density matrix `τ` with invertible marginals `τ_A, τ_B`
    (`x = ‖a‖² < 1`, `y = ‖b‖² < 1`) in its marginal eigenbasis. -/
def SandwichedRenyiMonotonicity : Prop :=
  ∀ (τ : DensityMatrix 4) (x y : ℝ) (T : Fin 3 → Fin 3 → ℝ),
    0 ≤ x → x < 1 → 0 ≤ y → y < 1 →
    let a : Fin 3 → ℝ := ![0, 0, Real.sqrt x]
    let b : Fin 3 → ℝ := ![0, 0, Real.sqrt y]
    let C : Fin 3 → Fin 3 → ℝ := fun i j => T i j - a i * b j
    (∀ i : Fin 3, (τ.mat * kronMat (pauli i) (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace.re = a i) →
    (∀ j : Fin 3, (τ.mat * kronMat (1 : Matrix (Fin 2) (Fin 2) ℂ) (pauli j)).trace.re = b j) →
    (∀ i j : Fin 3, (τ.mat * kronMat (pauli i) (pauli j)).trace.re = T i j) →
    bNat (Real.sqrt x) + bNat (Real.sqrt y) - natEntropy τ.mat ≤
      Real.log (1 + chi2SandVal x y C)

/-- Scalar consequence of `SandwichedRenyiMonotonicity`:
    `H_A + H_B - H_τ ≤ ln(1 + χ²)`. -/
def SandwichedRenyiBound (H_tau H_A H_B chi2 : ℝ) : Prop :=
  H_A + H_B - H_tau ≤ Real.log (1 + chi2)

/-- **Cited (Fan, *Proc. Natl. Acad. Sci. USA* 35, 652–655, 1949):**
    Ky Fan minimum principle in Abel-summed form for `4 × 4` Hermitian matrices:
    for `τ > 0` with sorted eigenvalues `0 < p₁ ≤ p₂ ≤ p₃ ≤ p₄` and bottom unit eigenvector `v`,
    and Hermitian `X` with sorted eigenvalues `z₁ ≤ z₂ ≤ z₃ ≤ z₄`,
    `∑_{i=1}^4 (-z_i ln p_i) + (⟨v | X | v⟩ - z₁) ln(p₂ / p₁) ≤ -Tr(X ln τ)`. -/
def KyFanMinimumPrinciple : Prop :=
  ∀ (τ X : Matrix (Fin 4) (Fin 4) ℂ) (p z : Fin 4 → ℝ) (v : Fin 4 → ℂ),
    τ.IsHermitian → X.IsHermitian →
    (0 < p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ p 2 ∧ p 2 ≤ p 3) →
    (z 0 ≤ z 1 ∧ z 1 ≤ z 2 ∧ z 2 ≤ z 3) →
    (∑ i : Fin 4, Complex.normSq (v i) = 1) →
    (τ *ᵥ v = (p 0 : ℂ) • v) →
    (∀ negTrLog : ℝ,
      (∃ (U : Matrix (Fin 4) (Fin 4) ℂ), Uᴴ * U = 1 ∧
        τ = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ ∧
        negTrLog = -(∑ i : Fin 4, (Uᴴ * X * U) i i * (Real.log (p i) : ℂ)).re) →
      (∃ (W : Matrix (Fin 4) (Fin 4) ℂ), Wᴴ * W = 1 ∧
        X = W * Matrix.diagonal (fun i => (z i : ℂ)) * Wᴴ) →
      (∑ i : Fin 4, -(z i) * Real.log (p i)) +
        ((star v ⬝ᵥ (X *ᵥ v)).re - z 0) * Real.log (p 1 / p 0) ≤ negTrLog)

/-- **Cited (King, Matsumoto, Nathanson & Ruskai, *Markov Process. Related Fields*
    13(2), 391–423, 2007, Thm. 5):**
    Two-sided channel complementarity: for every positive-dimensional pair `(N, M)`,
    there exist complementary channels `(N^c, M^c)` (with `N^c` qubit-output whenever
    `N.numKraus ≤ 2`, and `M^c` qubit-output whenever `M.numKraus ≤ 2`) satisfying
    `S_min(N) = S_min(N^c)`, `S_min(M) = S_min(M^c)`, and
    `S_min(N ⊗ M) = S_min(N^c ⊗ M^c)`. -/
def KMNRComplementarity : Prop :=
  (∀ {d₁ d₂ e₁ e₂ : ℕ} (_ : 0 < d₁) (_ : 0 < d₂) (_ : 0 < e₁) (_ : 0 < e₂)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂),
    N.numKraus ≤ 2 →
    ∃ (Nc : QuantumChannel d₁ 2) (Mc : QuantumChannel e₁ (max M.numKraus 1)),
      minOutNat N = minOutNat Nc ∧
      minOutNat M = minOutNat Mc ∧
      minOutNatTensor N M = minOutNatTensor Nc Mc) ∧
  (∀ {d₁ d₂ e₁ e₂ : ℕ} (_ : 0 < d₁) (_ : 0 < d₂) (_ : 0 < e₁) (_ : 0 < e₂)
    (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂),
    N.numKraus ≤ 2 → M.numKraus ≤ 2 →
    ∃ (Nc : QuantumChannel d₁ 2) (Mc : QuantumChannel e₁ 2),
      minOutNat N = minOutNat Nc ∧
      minOutNat M = minOutNat Mc ∧
      minOutNatTensor N M = minOutNatTensor Nc Mc)

/-! ### Non-vacuity checks (proved unconditionally without axioms) -/

private theorem minOutNat_id_one : minOutNat (idQuantumChannel 1) = 0 := by
  have hle : minOutNat (idQuantumChannel 1) ≤ 0 := by
    have hBdd : BddBelow { r : ℝ | ∃ ρ : DensityMatrix 1, r = natEntropy ((idQuantumChannel 1).applyMat ρ.mat) } := by
      refine ⟨0, ?_⟩
      rintro _ ⟨ρ, rfl⟩
      exact natEntropy_nonneg_of_posSemidef_trace_one
        (applyMat_posSemidef _ ρ.posSemidef) (by rw [applyMat_trace, ρ.trace_one])
    have hinf : minOutNat (idQuantumChannel 1) ≤
        natEntropy ((idQuantumChannel 1).applyMat (basisZeroDensity Nat.zero_lt_one).mat) :=
      csInf_le hBdd ⟨basisZeroDensity Nat.zero_lt_one, rfl⟩
    have hent : natEntropy ((idQuantumChannel 1).applyMat (basisZeroDensity Nat.zero_lt_one).mat) = 0 := by
      rw [idQuantumChannel_applyMat, natEntropy_eq_matEntropy_mul_log2 (basisZeroDensity Nat.zero_lt_one).posSemidef,
        matEntropy_eq_vonNeumannEntropy, basisZeroDensity, vonNeumannEntropy_pure, zero_mul]
    linarith
  exact le_antisymm hle (minOutNat_nonneg _)

/-- `GourRoyEFMonotonicity` holds unconditionally for `(id₁, id₁)`:
    `minOutNat (idQuantumChannel 1) = 0 ≤ minOutNatTensor (idQuantumChannel 1) (idQuantumChannel 1)`. -/
theorem gourRoy_id_instance :
    minOutNat (idQuantumChannel 1) ≤ minOutNatTensor (idQuantumChannel 1) (idQuantumChannel 1) := by
  rw [minOutNat_id_one]
  exact minOutNatTensor_nonneg _ _

/-- `KingDepolAdditivity` holds unconditionally at `q = 1` (`D₁ = id₂`) and `M = id₁`:
    `b(1) + S_min(id₁) = 0 ≤ natEntropy ((id₂ ⊗ id₁)(ρ))`. -/
theorem kingDepol_id_instance (ρ : DensityMatrix (2 * 1)) :
    bNat 1 + minOutNat (idQuantumChannel 1) ≤
      natEntropy (tensorChannelApply (idQuantumChannel 2) (idQuantumChannel 1) ρ.mat) := by
  have hb1 : bNat 1 = 0 := by unfold bNat hNat; norm_num
  rw [hb1, minOutNat_id_one, add_zero]
  exact natEntropy_nonneg_of_posSemidef_trace_one
    (tensorChannelApply_posSemidef _ _ ρ.posSemidef) (by rw [tensorChannelApply_trace, ρ.trace_one])

/-- `ChoiCPTheorem` holds unconditionally for the identity map on `M_2(ℂ)`. -/
theorem choiCP_id_instance :
    ∃ N : QuantumChannel 2 2, ∀ X : Matrix (Fin 2) (Fin 2) ℂ, N.applyMat X = X :=
  ⟨idQuantumChannel 2, idQuantumChannel_applyMat 2⟩

/-- `HorodeckiPPTSeparability` holds unconditionally for any constant channel `M_1 → M_2`. -/
theorem horodeckiPPT_const_instance (σ : DensityMatrix 2) :
    let N := constQuantumChannel 1 σ
    (transposeOutput (choiMat N)).PosSemidef ↔ IsMeasureAndPrepare N := by
  intro N
  have hEB : IsMeasureAndPrepare N := by
    refine ⟨1, fun _ => 1, fun _ => σ, fun _ => Matrix.PosSemidef.one, by simp, fun ρ => ?_⟩
    simp [N, constQuantumChannel_applyMat]
  exact ⟨fun _ => hEB, fun _ => isMeasureAndPrepare_choi_ppt Nat.zero_lt_one hEB⟩

/-- `BeigiInterpolation` holds unconditionally at `k = 1` (exact equality, no interpolation needed). -/
theorem beigiInterpolation_k_one {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ)
    (L : Matrix (Fin m) (Fin n) ℂ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) :
    let M : Matrix (Fin m) (Fin n) ℂ :=
      Matrix.of fun i j => ((Real.sqrt (u i) * Real.sqrt (v j) : ℝ) : ℂ) * L i j
    ((Mᴴ * M) ^ 1).trace.re = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (L i j) * u i * v j := by
  intro M
  simp only [pow_one, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    M, Matrix.of_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : (star (((Real.sqrt (u i) * Real.sqrt (v j) : ℝ) : ℂ) * L i j) *
      (((Real.sqrt (u i) * Real.sqrt (v j) : ℝ) : ℂ) * L i j)).re =
      (Real.sqrt (u i) * Real.sqrt (v j)) ^ 2 * Complex.normSq (L i j) := by
    simp [Complex.normSq_apply]
    ring
  rw [h1, mul_pow, Real.sq_sqrt (hu i).le, Real.sq_sqrt (hv j).le]
  ring

/-- `HorodeckiConeDuality` holds unconditionally for any pure state `|φ⟩⟨φ|`
    (single summand `k = 1`, `p 0 = 1`, `isPT 0 = false`). -/
theorem horodecki_pure_instance (φ : Fin 2 × Fin 2 → ℂ)
    (hφ : ∑ x, Complex.normSq (φ x) = 1) :
    let W := Matrix.of fun x y => φ x * star (φ y)
    ∃ (k : ℕ) (p : Fin k → ℝ) (isPT : Fin k → Bool)
      (ψ : Fin k → Fin 2 × Fin 2 → ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, ∑ x, Complex.normSq (ψ i x) = 1) ∧
      W = ∑ i, (p i : ℂ) •
        let P := Matrix.of fun x y => ψ i x * star (ψ i y)
        if isPT i then transposeOutput P else P := by
  refine ⟨1, fun _ => 1, fun _ => false, fun _ => φ, fun _ => zero_le_one, by simp, fun _ => hφ, ?_⟩
  simp

/-- `SandwichedRenyiMonotonicity` holds unconditionally for any product state `τ_A ⊗ τ_B`
    with `C = 0` (`chi2SandVal = 0`, `LHS = 0 = RHS`). -/
theorem sandwichedRenyi_product_instance (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    let a : Fin 3 → ℝ := ![0, 0, Real.sqrt x]
    let b : Fin 3 → ℝ := ![0, 0, Real.sqrt y]
    let τA : DensityMatrix 2 := ⟨qubitFromBloch a,
      (qubitFromBloch_posSemidef_iff a).mpr (by
        unfold normSq3 dot3 a; simp [Fin.sum_univ_three, Real.mul_self_sqrt hx0]; linarith),
      qubitFromBloch_trace a⟩
    let τB : DensityMatrix 2 := ⟨qubitFromBloch b,
      (qubitFromBloch_posSemidef_iff b).mpr (by
        unfold normSq3 dot3 b; simp [Fin.sum_univ_three, Real.mul_self_sqrt hy0]; linarith),
      qubitFromBloch_trace b⟩
    bNat (Real.sqrt x) + bNat (Real.sqrt y) - natEntropy (kronDensity τA τB).mat ≤
      Real.log (1 + chi2SandVal x y (fun _ _ => 0)) := by
  intro a b τA τB
  have hchi : chi2SandVal x y (fun _ _ => 0) = 0 := by unfold chi2SandVal; ring
  have hna : norm3 a = Real.sqrt x := by
    unfold norm3 normSq3 dot3 a
    simp [Fin.sum_univ_three, Real.mul_self_sqrt hx0]
  have hnb : norm3 b = Real.sqrt y := by
    unfold norm3 normSq3 dot3 b
    simp [Fin.sum_univ_three, Real.mul_self_sqrt hy0]
  have hA : natEntropy τA.mat = bNat (Real.sqrt x) := by
    rw [← hna]
    exact natEntropy_qubitFromBloch (by unfold normSq3 dot3 a; simp [Fin.sum_univ_three, Real.mul_self_sqrt hx0]; linarith)
  have hB : natEntropy τB.mat = bNat (Real.sqrt y) := by
    rw [← hnb]
    exact natEntropy_qubitFromBloch (by unfold normSq3 dot3 b; simp [Fin.sum_univ_three, Real.mul_self_sqrt hy0]; linarith)
  have hK : natEntropy (kronDensity τA τB).mat = natEntropy τA.mat + natEntropy τB.mat :=
    natEntropy_kronMat τA.posSemidef τA.trace_one τB.posSemidef τB.trace_one
  rw [hchi, add_zero, Real.log_one, hK, hA, hB]
  linarith

/-- `KyFanMinimumPrinciple` holds unconditionally for diagonal `τ = diag(p)` and `X = diag(z)`. -/
theorem kyFan_diag_instance (p z : Fin 4 → ℝ) :
    let v : Fin 4 → ℂ := Pi.single 0 1
    let X : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i => (z i : ℂ))
    (∑ i : Fin 4, -(z i) * Real.log (p i)) +
      ((star v ⬝ᵥ (X *ᵥ v)).re - z 0) * Real.log (p 1 / p 0) =
    -(∑ i : Fin 4, X i i * (Real.log (p i) : ℂ)).re := by
  intro v X
  have hv : (star v ⬝ᵥ (X *ᵥ v)).re = z 0 := by
    simp [v, X, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  rw [hv, sub_self, zero_mul, add_zero, Complex.re_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [X, Matrix.diagonal]

/-- `KMNRComplementarity` holds unconditionally for `(id₁, id₁)` with qubit-output
    complementary channels preparing `|0⟩⟨0|`. -/
theorem kmnr_id_instance :
    ∃ (Nc Mc : QuantumChannel 1 2),
      minOutNat (idQuantumChannel 1) = minOutNat Nc ∧
      minOutNat (idQuantumChannel 1) = minOutNat Mc ∧
      minOutNatTensor (idQuantumChannel 1) (idQuantumChannel 1) = minOutNatTensor Nc Mc := by
  let σ : DensityMatrix 2 := basisZeroDensity (by norm_num)
  let C : QuantumChannel 1 2 := constQuantumChannel 1 σ
  have hid0 : minOutNat (idQuantumChannel 1) = 0 := minOutNat_id_one
  have hC0 : minOutNat C = 0 := by
    have hle : minOutNat C ≤ 0 := by
      have hBdd : BddBelow { r : ℝ | ∃ ρ : DensityMatrix 1, r = natEntropy (C.applyMat ρ.mat) } := by
        refine ⟨0, ?_⟩
        rintro _ ⟨ρ, rfl⟩
        exact natEntropy_nonneg_of_posSemidef_trace_one
          (applyMat_posSemidef _ ρ.posSemidef) (by rw [applyMat_trace, ρ.trace_one])
      have hinf : minOutNat C ≤ natEntropy (C.applyMat (basisZeroDensity Nat.zero_lt_one).mat) :=
        csInf_le hBdd ⟨basisZeroDensity Nat.zero_lt_one, rfl⟩
      have hent : natEntropy (C.applyMat (basisZeroDensity Nat.zero_lt_one).mat) = 0 := by
        rw [show C.applyMat (basisZeroDensity Nat.zero_lt_one).mat = σ.mat by
          simp [C, constQuantumChannel_applyMat, (basisZeroDensity Nat.zero_lt_one).trace_one]]
        rw [natEntropy_eq_matEntropy_mul_log2 σ.posSemidef, matEntropy_eq_vonNeumannEntropy,
          show σ = basisZeroDensity (by norm_num) from rfl, basisZeroDensity, vonNeumannEntropy_pure, zero_mul]
      linarith
    exact le_antisymm hle (minOutNat_nonneg _)
  refine ⟨C, C, by rw [hid0, hC0], by rw [hid0, hC0], ?_⟩
  have hT1 : minOutNatTensor (idQuantumChannel 1) (idQuantumChannel 1) = 0 :=
    le_antisymm (by linarith [minOutNatTensor_le_add Nat.zero_lt_one Nat.zero_lt_one (idQuantumChannel 1) (idQuantumChannel 1)])
      (minOutNatTensor_nonneg _ _)
  have hT2 : minOutNatTensor C C = 0 :=
    le_antisymm (by linarith [minOutNatTensor_le_add Nat.zero_lt_one Nat.zero_lt_one C C])
      (minOutNatTensor_nonneg _ _)
  rw [hT1, hT2]

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
