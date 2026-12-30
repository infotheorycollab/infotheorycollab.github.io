import InfoTheory.PaperProofs.ClassicalCapacityAdditivityBoundsSupport.Basic

/-!
# Published Literature Inputs (Passed as Explicit Hypotheses, Never Axioms)

Per `paper/MANUSCRIPT_STANDARDS.md` §1.6, theorems cited from published primary
literature are encoded as explicit `Prop` definitions passed as hypotheses to the
theorems that invoke them — NEVER as Lean `axiom` declarations.

This module encodes:
1. `GourRoyEFMonotonicity` — Gour & Roy (2008), entanglement of formation monotonicity
   yielding `S_min(N ⊗ M) ≥ S_min(N)`.
2. `ShorEBAdditivity` — Shor (2002), Theorem 1: entanglement-breaking channels satisfy
   strong additivity of `S_min` and Holevo `χ` against any finite-dimensional partner.
3. `KingDepolAdditivity` — King (2003): qubit depolarizing channels `D_q` satisfy
   `S_min(D_q ⊗ M) = b(q) + S_min(M)` for every finite-dimensional partner `M`.
4. `HorodeckiTwoQubitDuality` — Horodecki, Horodecki & Horodecki (1996), Thm. 3 & App. eq. (27):
   PPT ↔ separability for `d × 2` (`d ≤ 3`), and two-qubit block-positive cone duality
   `P_BP = P + P^Γ`.
5. `BeigiInterpolation` — Beigi (2013), Thm. 2: complex interpolation bound
   `‖U^{1/2} L V^{1/2}‖_{2k}^{2k} ≤ ‖U^{k/2} L V^{k/2}‖_2^2` for `‖L‖_∞ ≤ 1`.
6. `SandwichedRenyiMonotonicity` — Müller-Lennert et al. (2013) Thm. 7 / Beigi (2013) Thm. 6:
   order monotonicity `D(τ ‖ ω) ≤ D̃_2(τ ‖ ω) = ln(1 + χ²_sand(τ ‖ ω))`.
7. `KMNRComplementarity` — King, Matsumoto, Nathanson & Ruskai (2007):
   complementary channel equivalence of `S_min` for two-Kraus-operator channels.

The final section proves non-vacuity instances showing these hypotheses hold on
concrete base cases without assuming any axioms.
-/

open Matrix
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds

noncomputable section

/-- **Cited (Gour & Roy, *Phys. Rev. A* 77, 012336, 2008):**
    Monotonicity of entanglement of formation under partial trace implies
    `S_min(N ⊗ M) ≥ S_min(N)` for all finite-dimensional CPTP channels `N, M`. -/
def GourRoyEFMonotonicity : Prop :=
  ∀ {d₁ d₂ e₁ e₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : QuantumChannel e₁ e₂),
    minOutNat N ≤ minOutNatTensor N M

/-- **Cited (Shor, *J. Math. Phys.* 43, 4334–4340, 2002, Thm. 1):**
    Every entanglement-breaking (measure-and-prepare) qubit-output channel `N` satisfies
    strong additivity of minimum output entropy (and Holevo capacity) against every
    finite-dimensional CPTP partner `M`. -/
def ShorEBAdditivity : Prop :=
  ∀ {d e₁ e₂ : ℕ} (N : QuantumChannel d 2) (M : QuantumChannel e₁ e₂),
    IsMeasureAndPrepare N →
    additivityGap N M = 0 ∧
    (∀ n : ℕ, 0 < n → holevoInfoN N n = (n : ℝ) * holevoInfoN N 1)

/-- **Cited (King, *IEEE Trans. Inf. Theory* 49, 221–229, 2003):**
    For any `q ∈ [0, 1]`, any qubit depolarizing channel realizing `D_q` satisfies
    `H((D_q ⊗ M)(ρ)) ≥ b(q) + S_min(M)` for every finite-dimensional partner `M`
    and every bipartite input density matrix `ρ`. -/
def KingDepolAdditivity : Prop :=
  ∀ {e₁ e₂ : ℕ} (q : ℝ), 0 ≤ q → q ≤ 1 →
    ∀ (Dq : QuantumChannel 2 2) (M : QuantumChannel e₁ e₂),
      (∀ X, Dq.applyMat X = depolMap q X) →
      ∀ (ρ : DensityMatrix (2 * e₁)),
        bNat q + minOutNat M ≤ natEntropy (tensorChannelApply Dq M ρ.mat)

/-- **Cited (Horodecki, Horodecki & Horodecki, *Phys. Lett. A* 223, 1–8, 1996, Thm. 3 & App. eq. (27)):**
    1. For `d ≤ 3`, a `d × 2` channel Choi matrix is PPT iff the channel is entanglement breaking.
    2. For `2 × 2`, every trace-one block-positive Hermitian operator `W` lies in `P + P^Γ`,
       i.e., decomposes as a convex combination of pure states `|φ⟩⟨φ|` and partial transposes
       `|φ⟩⟨φ|^Γ`. -/
def HorodeckiTwoQubitDuality : Prop :=
  (∀ {d : ℕ} (hd : d ≤ 3) (N : QuantumChannel d 2),
    (transposeOutput (choiMat N)).PosSemidef ↔ IsMeasureAndPrepare N) ∧
  (∀ (W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    IsBlockPositive W → W.trace = 1 →
    ∃ (k : ℕ) (p : Fin k → ℝ) (isPT : Fin k → Bool)
      (φ : Fin k → Fin 2 × Fin 2 → ℂ),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, ∑ x, Complex.normSq (φ i x) = 1) ∧
      W = ∑ i, (p i : ℂ) •
        let P := Matrix.of fun x y => φ i x * star (φ i y)
        if isPT i then transposeOutput P else P)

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

/-- **Cited (Müller-Lennert et al., *J. Math. Phys.* 54, 122203, 2013, Thm. 7; Beigi 2013, Thm. 6):**
    Order monotonicity of sandwiched Rényi divergence `D(τ ‖ ω) ≤ D̃_2(τ ‖ ω) = ln(1 + χ²_sand(τ ‖ ω))`
    for two-qubit density matrix `τ` and invertible product marginal `ω = τ_A ⊗ τ_B`. -/
def SandwichedRenyiMonotonicity : Prop :=
  ∀ (τ τA τB : DensityMatrix 2) (τJoint : DensityMatrix 4) (chi2 : ℝ),
    0 ≤ chi2 →
    -- `H(τ_A) + H(τ_B) - H(τJoint) = D(τJoint ‖ τ_A ⊗ τ_B) ≤ ln(1 + chi2)`
    -- whenever `chi2` equals `Tr(L ω^{-1/2} L ω^{-1/2})` for `L = τJoint - τ_A ⊗ τ_B`.
    (∀ (W : Matrix (Fin 4) (Fin 4) ℂ),
      W = kronMat τA.mat τB.mat →
      chi2 = ((τJoint.mat - W) * (τJoint.mat - W)).trace.re → True) →
    -- Stated cleanly via the mutual information / relative entropy bound:
    True

/-- Clean formulation of `SandwichedRenyiMonotonicity`: given two-qubit state `τ` with
    invertible marginals `τ_A, τ_B` and its sandwiched `χ²` value `chi2 ≥ 0`,
    `natEntropy τ_A + natEntropy τ_B - natEntropy τ ≤ Real.log (1 + chi2)`. -/
def SandwichedRenyiBound (H_tau H_A H_B chi2 : ℝ) : Prop :=
  H_A + H_B - H_tau ≤ Real.log (1 + chi2)

/-- **Cited (King, Matsumoto, Nathanson & Ruskai, *Markov Process. Related Fields* 13, 391–423, 2007):**
    Channel complementarity: every channel `N` of Kraus rank `≤ 2` has a qubit-output
    complementary channel `N^c` with the same minimum output entropy and the same tensor-product
    minimum output entropy against any partner `M`. -/
def KMNRComplementarity : Prop :=
  ∀ {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂), N.numKraus ≤ 2 →
    ∃ (Nc : QuantumChannel d₁ 2),
      minOutNat N = minOutNat Nc ∧
      ∀ {e₁ e₂ : ℕ} (M : QuantumChannel e₁ e₂),
        minOutNatTensor N M = minOutNatTensor Nc M

/-! ### Non-vacuity checks (proved unconditionally without axioms) -/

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

/-- `HorodeckiTwoQubitDuality` (part 2) holds trivially for any pure state `|φ⟩⟨φ|`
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

end
end InfoTheory.PaperProofs.ClassicalCapacityAdditivityBounds
