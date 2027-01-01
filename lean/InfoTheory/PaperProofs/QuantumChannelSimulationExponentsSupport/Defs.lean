module
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.EReal.Operations

@[expose] public section

/-!
# Operational Foundations for Quantum Channel Simulation Exponents

Defines finite-dimensional quantum channels, Choi operators, root fidelity, purified distance,
worst-case entangled-input purified distance, half-diamond distance, sandwiched Rényi divergence
and channel mutual informations `I_α, I, I_max`, exponent functions `G(r), L(r)`,
entanglement-assisted (EA, with arbitrary finite- or separable infinite-dimensional ancillas),
shared-randomness (SR), and non-signaling (NS) simulation classes, optimal simulation errors,
asymptotic lower/upper reliability exponents in `EReal`, and the four benchmark channel families
(quantum-flagged Weyl–replacer / erasure, rank-1 QC measurement, Werner–Holevo, and qubit
amplitude damping).
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumChannelSimulationExponents

open scoped BigOperators Matrix ComplexOrder
open Matrix Filter

/-! ### 0. Finite-Dimensional States, Channels, Kronecker Product, Partial Trace -/

/-- A `d × d` density matrix: positive semidefinite with trace 1. -/
structure DensityMatrix (d : ℕ) where
  mat : Matrix (Fin d) (Fin d) ℂ
  posSemidef : mat.PosSemidef
  trace_one : mat.trace = 1

/-- A completely positive trace-preserving (CPTP) quantum channel `M_{d₁}(ℂ) → M_{d₂}(ℂ)`
    given by a finite Kraus representation `{K_a}` with `∑_a K_aᴴ K_a = I`. -/
structure QuantumChannel (d₁ d₂ : ℕ) where
  numKraus : ℕ
  kraus : Fin numKraus → Matrix (Fin d₂) (Fin d₁) ℂ
  tracePreserving : ∑ a : Fin numKraus, (kraus a)ᴴ * (kraus a) = 1

/-- Action of a CPTP channel on a matrix `ρ`. -/
def QuantumChannel.applyMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) : Matrix (Fin d₂) (Fin d₂) ℂ :=
  ∑ a : Fin N.numKraus, N.kraus a * ρ * (N.kraus a)ᴴ

/-- Kronecker tensor product of two complex matrices. -/
def kronMat {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ) :
    Matrix (Fin (m₁ * m₂)) (Fin (n₁ * n₂)) ℂ :=
  Matrix.of fun i j =>
    let hm : 0 < m₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
    let hn : 0 < n₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ j.2)
    A ⟨i.1 / m₂, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
      ⟨j.1 / n₂, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ *
    B ⟨i.1 % m₂, Nat.mod_lt _ hm⟩ ⟨j.1 % n₂, Nat.mod_lt _ hn⟩

/-- Action of tensor product channel `(N₁ ⊗ N₂)(ρ)` directly via Kraus operators `K_a ⊗ L_b`. -/
def tensorChannelApply {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (ρ : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    Matrix (Fin (d₂ * e₂)) (Fin (d₂ * e₂)) ℂ :=
  ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
    kronMat (N₁.kraus a) (N₂.kraus b) * ρ * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ

/-- Partial trace over the second subsystem of a bipartite `dA × dB` matrix. -/
def partialTraceB {dA dB : ℕ} (ρ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun a₁ a₂ =>
    ∑ b : Fin dB,
      ρ ⟨a₁.1 * dB + b.1, by
          calc a₁.1 * dB + b.1 < a₁.1 * dB + dB := Nat.add_lt_add_left b.2 _
            _ = (a₁.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a₁.2⟩
        ⟨a₂.1 * dB + b.1, by
          calc a₂.1 * dB + b.1 < a₂.1 * dB + dB := Nat.add_lt_add_left b.2 _
            _ = (a₂.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a₂.2⟩

/-- Partial trace over the first subsystem of a bipartite `dA × dB` matrix. -/
def partialTraceA {dA dB : ℕ} (ρ : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun b₁ b₂ =>
    ∑ a : Fin dA,
      ρ ⟨a.1 * dB + b₁.1, by
          calc a.1 * dB + b₁.1 < a.1 * dB + dB := Nat.add_lt_add_left b₁.2 _
            _ = (a.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a.2⟩
        ⟨a.1 * dB + b₂.1, by
          calc a.1 * dB + b₂.1 < a.1 * dB + dB := Nat.add_lt_add_left b₂.2 _
            _ = (a.1 + 1) * dB := by ring
            _ ≤ dA * dB := Nat.mul_le_mul_right dB a.2⟩

/-! ### 1. Matrix Spectral Powers, Fidelity, Purified Distance, and Trace Distance -/

/-- Spectral real power `A^s` of a positive semidefinite matrix `A` (0 if not PSD). -/
def matPower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (s : ℝ) : Matrix (Fin d) (Fin d) ℂ := by
  classical
  exact if h : A.PosSemidef then
    let U : Matrix (Fin d) (Fin d) ℂ := h.isHermitian.eigenvectorUnitary
    U * Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) * Uᴴ
  else 0

/-- Matrix square root `√A` of a positive semidefinite matrix `A`. -/
def matSqrt {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  matPower A (1 / 2 : ℝ)

/-- Schatten 1-norm (trace norm) `‖A‖₁ = Tr(√(Aᴴ A))`. -/
def traceNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (matSqrt (Aᴴ * A)).trace.re

/-- Root fidelity `F(ρ, σ) = Tr(√(√ρ σ √ρ))` between density matrices. -/
def rootFidelity {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (matSqrt (matSqrt ρ * σ * matSqrt ρ)).trace.re

/-- Purified distance `P(ρ, σ) = √(1 - F(ρ, σ)²)` between quantum states. -/
def purifiedDist {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (max 0 (1 - (rootFidelity ρ σ) ^ 2))

/-- Half trace distance `½ ‖ρ - σ‖₁` between matrices. -/
def halfTraceDist {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (1 / 2 : ℝ) * traceNorm (ρ - σ)

/-- Pure state density matrix `|ψ⟩⟨ψ|` for a vector `ψ : Fin d → ℂ`. -/
def ketBra {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Unit vector predicate `∑ i, ‖ψ i‖² = 1`. -/
def IsUnitVec {d : ℕ} (ψ : Fin d → ℂ) : Prop :=
  ∑ i : Fin d, ‖ψ i‖ ^ 2 = 1

/-- Identity quantum channel on `ℂ^d`. -/
def idChannel (d : ℕ) : QuantumChannel d d where
  numKraus := 1
  kraus := fun _ => 1
  tracePreserving := by simp

/-- Tensor product of two quantum channels `N₁ ⊗ N₂`. -/
def tensorChannel {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂) :
    QuantumChannel (d₁ * e₁) (d₂ * e₂) where
  numKraus := N₁.numKraus * N₂.numKraus
  kraus := fun idx =>
    have h2 : 0 < N₂.numKraus := Nat.pos_of_ne_zero (fun h => by
      have h0 : idx.1 < 0 := by simpa [h] using idx.2
      exact Nat.not_lt_zero _ h0)
    let a : Fin N₁.numKraus := ⟨idx.1 / N₂.numKraus, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
    let b : Fin N₂.numKraus := ⟨idx.1 % N₂.numKraus, Nat.mod_lt _ h2⟩
    kronMat (N₁.kraus a) (N₂.kraus b)
  tracePreserving := by
    ext i j
    have he₁ : 0 < e₁ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ i.2)
    let i₁ : Fin d₁ := ⟨i.1 / e₁, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩
    let i₂ : Fin e₁ := ⟨i.1 % e₁, Nat.mod_lt _ he₁⟩
    let j₁ : Fin d₁ := ⟨j.1 / e₁, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩
    let j₂ : Fin e₁ := ⟨j.1 % e₁, Nat.mod_lt _ he₁⟩
    have h1 := congrFun (congrFun N₁.tracePreserving i₁) j₁
    have h2 := congrFun (congrFun N₂.tracePreserving i₂) j₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2 ⊢
    by_cases hN2 : N₂.numKraus = 0
    · have h2z : (0 : ℂ) = if i₂ = j₂ then 1 else 0 := by
        simpa [hN2] using h2
      by_cases hij : i₂ = j₂
      · simp [hij] at h2z
      · have hij' : i ≠ j := fun h => hij (by subst h; rfl)
        simp [hN2, hij']
    · have hN2pos : 0 < N₂.numKraus := Nat.pos_of_ne_zero hN2
      have hpair : ∀ (f : Fin (N₁.numKraus * N₂.numKraus) → ℂ),
          ∑ idx : Fin (N₁.numKraus * N₂.numKraus), f idx =
          ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
            f ⟨a.1 * N₂.numKraus + b.1, by
              calc a.1 * N₂.numKraus + b.1 < a.1 * N₂.numKraus + N₂.numKraus := Nat.add_lt_add_left b.2 _
                _ = (a.1 + 1) * N₂.numKraus := by ring
                _ ≤ N₁.numKraus * N₂.numKraus := Nat.mul_le_mul_right _ a.2⟩ := by
        intro f
        rw [← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
        congr 1; ext; simp only [finProdFinEquiv_apply_val]; ring
      rw [hpair]
      have hinner : ∀ (a : Fin N₁.numKraus) (b : Fin N₂.numKraus),
          (∑ k : Fin (d₂ * e₂),
            star (kronMat (N₁.kraus a) (N₂.kraus b) k i) *
              kronMat (N₁.kraus a) (N₂.kraus b) k j) =
          (∑ k₁ : Fin d₂, star (N₁.kraus a k₁ i₁) * N₁.kraus a k₁ j₁) *
          (∑ k₂ : Fin e₂, star (N₂.kraus b k₂ i₂) * N₂.kraus b k₂ j₂) := by
        intro a b
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
        have he₂ : 0 < e₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ p.2.2)
        have hdiv : (⟨(p.2.1 + e₂ * p.1.1) / e₂, by
            have hlt : p.2.1 + e₂ * p.1.1 < d₂ * e₂ := by
              have := (finProdFinEquiv p).2
              simpa [finProdFinEquiv_apply_val] using this
            exact Nat.div_lt_of_lt_mul (by nlinarith)⟩ : Fin d₂) = p.1 := by
          ext; dsimp only; rw [Nat.add_mul_div_left _ _ he₂, Nat.div_eq_of_lt p.2.2, zero_add]
        have hmod : (⟨(p.2.1 + e₂ * p.1.1) % e₂, Nat.mod_lt _ he₂⟩ : Fin e₂) = p.2 := by
          ext; dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.2]
        simp only [kronMat, Matrix.of_apply, finProdFinEquiv_apply_val, star_mul']
        rw [hdiv, hmod]
        change star (N₁.kraus a p.1 i₁) * N₁.kraus a p.1 j₁ * (star (N₂.kraus b p.2 i₂) * N₂.kraus b p.2 j₂) =
          star (N₁.kraus a p.1 i₁) * star (N₂.kraus b p.2 i₂) * (N₁.kraus a p.1 j₁ * N₂.kraus b p.2 j₂)
        ring
      have hsimp : ∀ (a : Fin N₁.numKraus) (b : Fin N₂.numKraus),
          (⟨(a.1 * N₂.numKraus + b.1) / N₂.numKraus,
            Nat.div_lt_of_lt_mul (by
              have hlt : a.1 * N₂.numKraus + b.1 < N₁.numKraus * N₂.numKraus := by
                calc a.1 * N₂.numKraus + b.1 < a.1 * N₂.numKraus + N₂.numKraus := Nat.add_lt_add_left b.2 _
                  _ = (a.1 + 1) * N₂.numKraus := by ring
                  _ ≤ N₁.numKraus * N₂.numKraus := Nat.mul_le_mul_right _ a.2
              nlinarith)⟩ : Fin N₁.numKraus) = a ∧
          (⟨(a.1 * N₂.numKraus + b.1) % N₂.numKraus, Nat.mod_lt _ hN2pos⟩ : Fin N₂.numKraus) = b := by
        intro a b
        constructor <;> ext
        · dsimp only; rw [mul_comm, Nat.mul_add_div hN2pos, Nat.div_eq_of_lt b.2, add_zero]
        · dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      calc ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
            ∑ k : Fin (d₂ * e₂),
              star (kronMat (N₁.kraus ⟨(a.1 * N₂.numKraus + b.1) / N₂.numKraus, _⟩)
                            (N₂.kraus ⟨(a.1 * N₂.numKraus + b.1) % N₂.numKraus, _⟩) k i) *
              kronMat (N₁.kraus ⟨(a.1 * N₂.numKraus + b.1) / N₂.numKraus, _⟩)
                      (N₂.kraus ⟨(a.1 * N₂.numKraus + b.1) % N₂.numKraus, _⟩) k j
          = ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
              (∑ k₁ : Fin d₂, star (N₁.kraus a k₁ i₁) * N₁.kraus a k₁ j₁) *
              (∑ k₂ : Fin e₂, star (N₂.kraus b k₂ i₂) * N₂.kraus b k₂ j₂) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [(hsimp a b).1, (hsimp a b).2]
            exact hinner a b
        _ = (∑ a : Fin N₁.numKraus, ∑ k₁ : Fin d₂, star (N₁.kraus a k₁ i₁) * N₁.kraus a k₁ j₁) *
            (∑ b : Fin N₂.numKraus, ∑ k₂ : Fin e₂, star (N₂.kraus b k₂ i₂) * N₂.kraus b k₂ j₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
        _ = (if i₁ = j₁ then (1 : ℂ) else 0) * (if i₂ = j₂ then (1 : ℂ) else 0) := by
            rw [h1, h2]
        _ = if i = j then 1 else 0 := by
            have heq : (i = j) ↔ (i₁ = j₁ ∧ i₂ = j₂) := by
              constructor
              · intro h; subst h; exact ⟨rfl, rfl⟩
              · rintro ⟨h1', h2'⟩
                ext
                have h1v : i.1 / e₁ = j.1 / e₁ := congrArg Fin.val h1'
                have h2v : i.1 % e₁ = j.1 % e₁ := congrArg Fin.val h2'
                have hi := Nat.div_add_mod i.1 e₁
                have hj := Nat.div_add_mod j.1 e₁
                rw [← hi, ← hj, h1v, h2v]
            by_cases h : i = j
            · have ⟨h1', h2'⟩ := heq.mp h
              simp [h, h1', h2']
            · simp only [h, ↓reduceIte]
              by_cases h1' : i₁ = j₁
              · have h2' : i₂ ≠ j₂ := fun h2' => h (heq.mpr ⟨h1', h2'⟩)
                simp [h1', h2']
              · simp [h1']

/-- `n`-fold tensor power of a quantum channel `N^{⊗ n}`. -/
def channelPower {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : (n : ℕ) → QuantumChannel (d₁ ^ n) (d₂ ^ n)
  | 0 => idChannel 1
  | n + 1 => tensorChannel (channelPower N n) N

/-! ### 2. Choi Operator, Channel Distances, and Sandwiched Rényi Quantities -/

/-- Unnormalized Choi operator `J_N = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|)`. -/
def choiMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  Matrix.of fun p q =>
    have hd₂ : 0 < d₂ := Nat.pos_of_ne_zero (fun h => by subst h; exact Nat.not_lt_zero _ p.2)
    let i : Fin d₁ := ⟨p.1 / d₂, Nat.div_lt_of_lt_mul (by have := p.2; nlinarith)⟩
    let a : Fin d₂ := ⟨p.1 % d₂, Nat.mod_lt _ hd₂⟩
    let j : Fin d₁ := ⟨q.1 / d₂, Nat.div_lt_of_lt_mul (by have := q.2; nlinarith)⟩
    let b : Fin d₂ := ⟨q.1 % d₂, Nat.mod_lt _ hd₂⟩
    (N.applyMat (Matrix.single i j (1 : ℂ))) a b

/-- Normalized Choi state `ω_N = J_N / d₁`. -/
def choiState {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ :=
  ((d₁ : ℂ)⁻¹) • choiMat N

/-- Maximally entangled state vector `|Φ_d⟩ = d^{-1/2} ∑_i |i, i⟩`. -/
def maxEntVec (d : ℕ) : Fin (d * d) → ℂ := fun p =>
  if p.1 / d = p.1 % d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0

/-- Maximally entangled state density matrix `Φ_d = |Φ_d⟩⟨Φ_d|`. -/
def maxEntMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ketBra (maxEntVec d)

/-- Worst-case entangled-input purified distance `P(N, M) = sup_{|ψ⟩_{RA}} P((id_R ⊗ N)(ψ), (id_R ⊗ M)(ψ))`. -/
def channelPurifiedDist {d₁ d₂ : ℕ} (N M : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ ψ : Fin (d₁ * d₁) → ℂ, IsUnitVec ψ ∧
    r = purifiedDist (tensorChannelApply (idChannel d₁) N (ketBra ψ))
                     (tensorChannelApply (idChannel d₁) M (ketBra ψ)) }

/-- Half-diamond distance `½ ‖N - M‖_◇ = sup_{|ψ⟩_{RA}} ½ ‖(id_R ⊗ (N - M))(ψ)‖₁`. -/
def halfDiamondDist {d₁ d₂ : ℕ} (N M : QuantumChannel d₁ d₂) : ℝ :=
  sSup { r : ℝ | ∃ ψ : Fin (d₁ * d₁) → ℂ, IsUnitVec ψ ∧
    r = halfTraceDist (tensorChannelApply (idChannel d₁) N (ketBra ψ))
                      (tensorChannelApply (idChannel d₁) M (ketBra ψ)) }

/-- Complete-positivity order `M ≥ c · N` expressed via Choi matrices `J_M - c J_N ≽ 0`. -/
def cpGe {d₁ d₂ : ℕ} (M N : QuantumChannel d₁ d₂) (c : ℝ) : Prop :=
  (choiMat M - (c : ℂ) • choiMat N).PosSemidef

/-- Support inclusion `supp(ρ) ⊆ supp(σ)` (equivalently `ker(σ) ⊆ ker(ρ)`). -/
def SupportLe {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∀ v : Fin d → ℂ, σ.mulVec v = 0 → ρ.mulVec v = 0

/-- Sandwiched Rényi divergence `D̃_α(ρ ‖ σ)` for `α > 1` in `EReal` (`⊤` if `supp(ρ) ⊄ supp(σ)`). -/
def sandwichedRenyi {d : ℕ} (α : ℝ) (ρ σ : Matrix (Fin d) (Fin d) ℂ) : EReal := by
  classical
  exact if SupportLe ρ σ then
    let s := (1 - α) / (2 * α)
    let M := matPower σ s * ρ * matPower σ s
    ((Real.logb 2 (matPower M α).trace.re / (α - 1) : ℝ) : EReal)
  else ⊤

/-- Quantum relative entropy `D₁(ρ ‖ σ)` in `EReal`. -/
def quantumKL {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : EReal := by
  classical
  exact if SupportLe ρ σ then
    let hρ := ρ.IsHermitian
    let hσ := σ.IsHermitian
    if h1 : hρ ∧ hσ then
      let Uρ : Matrix (Fin d) (Fin d) ℂ := h1.1.eigenvectorUnitary
      let Uσ : Matrix (Fin d) (Fin d) ℂ := h1.2.eigenvectorUnitary
      let logρ := Uρ * Matrix.diagonal (fun i =>
        if h1.1.eigenvalues i > 0 then ((Real.logb 2 (h1.1.eigenvalues i) : ℝ) : ℂ) else 0) * Uρᴴ
      let logσ := Uσ * Matrix.diagonal (fun i =>
        if h1.2.eigenvalues i > 0 then ((Real.logb 2 (h1.2.eigenvalues i) : ℝ) : ℂ) else 0) * Uσᴴ
      (((ρ * (logρ - logσ)).trace.re : ℝ) : EReal)
    else ⊤
  else ⊤

/-- Quantum max-relative entropy `D_max(ρ ‖ σ) = log₂ inf { λ ≥ 0 | ρ ≤ λ σ }` in `EReal`. -/
def quantumDmax {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ) : EReal := by
  classical
  exact if ∃ lam : ℝ, 0 ≤ lam ∧ ((lam : ℂ) • σ - ρ).PosSemidef then
    ((Real.logb 2 (sInf { lam : ℝ | 0 ≤ lam ∧ ((lam : ℂ) • σ - ρ).PosSemidef }) : ℝ) : EReal)
  else ⊤

/-- Order-`α` sandwiched Rényi channel mutual information `I_α(N)` (`α > 1`). -/
def channelRenyiMI {d₁ d₂ : ℕ} (α : ℝ) (N : QuantumChannel d₁ d₂) : EReal :=
  sSup { v : EReal | ∃ ψ : Fin (d₁ * d₁) → ℂ, IsUnitVec ψ ∧
    let ωRB := tensorChannelApply (idChannel d₁) N (ketBra ψ)
    let ωR := partialTraceB (ketBra ψ)
    v = sInf { w : EReal | ∃ σ : DensityMatrix d₂, w = sandwichedRenyi α ωRB (kronMat ωR σ.mat) } }

/-- Channel mutual information `I(N)` (quantum entanglement-assisted mutual information). -/
def channelMI {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : EReal :=
  sSup { v : EReal | ∃ ψ : Fin (d₁ * d₁) → ℂ, IsUnitVec ψ ∧
    let ωRB := tensorChannelApply (idChannel d₁) N (ketBra ψ)
    let ωR := partialTraceB (ketBra ψ)
    v = sInf { w : EReal | ∃ σ : DensityMatrix d₂, w = quantumKL ωRB (kronMat ωR σ.mat) } }

/-- Channel max-information `I_max(N)`. -/
def channelImax {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) : EReal :=
  sSup { v : EReal | ∃ ψ : Fin (d₁ * d₁) → ℂ, IsUnitVec ψ ∧
    let ωRB := tensorChannelApply (idChannel d₁) N (ketBra ψ)
    let ωR := partialTraceB (ketBra ψ)
    v = sInf { w : EReal | ∃ σ : DensityMatrix d₂, w = quantumDmax ωRB (kronMat ωR σ.mat) } }

/-- Interior exponent function `G(r) = ½ sup_{s ≥ 0} s (r - I_{1+s}(N))`. -/
def expG {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup { v : ℝ | ∃ s : ℝ, 0 < s ∧ v = s * (r - (channelRenyiMI (1 + s) N).toReal) }

/-- Low-rate exponent function `L(r) = ½ sup_{0 < s ≤ 1} s (r - I_{1+s}(N))`. -/
def expL {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * sSup { v : ℝ | ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
    v = s * (r - (channelRenyiMI (1 + s) N).toReal) }

/-! ### 3. Classical and CQ Channels -/

/-- A finite classical channel `W(y | x)`. -/
structure ClassicalChannel (X Y : Type*) [Fintype X] [Fintype Y] where
  prob : X → Y → ℝ
  nonneg : ∀ x y, 0 ≤ prob x y
  sum_one : ∀ x, ∑ y : Y, prob x y = 1

/-- Classical root fidelity `F(p, q) = ∑_y √(p(y) q(y))`. -/
def classicalFidelity {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  ∑ y : Y, Real.sqrt (p y * q y)

/-- Classical purified distance `P(p, q) = √(max(0, 1 - F(p, q)²))`. -/
def classicalPurifiedDist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  Real.sqrt (max 0 (1 - (classicalFidelity p q) ^ 2))

/-- Classical total variation distance `½ ∑_y |p(y) - q(y)|`. -/
def classicalTVDist {Y : Type*} [Fintype Y] (p q : Y → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : Y, |p y - q y|

/-- Worst-input purified distance between classical channels. -/
def classicalChannelPurifiedDist {X Y : Type*} [Fintype X] [Fintype Y]
    (W Q : ClassicalChannel X Y) : ℝ :=
  sSup { r : ℝ | ∃ x : X, r = classicalPurifiedDist (W.prob x) (Q.prob x) }

/-- Worst-input TV distance between classical channels. -/
def classicalChannelTVDist {X Y : Type*} [Fintype X] [Fintype Y]
    (W Q : ClassicalChannel X Y) : ℝ :=
  sSup { r : ℝ | ∃ x : X, r = classicalTVDist (W.prob x) (Q.prob x) }

/-- `n`-fold tensor power of a classical channel `W^{⊗ n}`. -/
def classicalPower {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (n : ℕ) : ClassicalChannel (Fin n → X) (Fin n → Y) where
  prob := fun x y => ∏ i : Fin n, W.prob (x i) (y i)
  nonneg := fun x y => Finset.prod_nonneg (fun i _ => W.nonneg (x i) (y i))
  sum_one := fun x => by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => W.sum_one (x i))

/-- Classical max-information exponent `2^{I_max(W)} = ∑_y max_x W(y|x)`. -/
def classicalK {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (W : ClassicalChannel X Y) : ℝ :=
  ∑ y : Y, sSup { r : ℝ | ∃ x : X, r = W.prob x y }

/-- Classical max-information `I_max(W) = log₂ (∑_y max_x W(y|x))`. -/
def classicalImax {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X]
    (W : ClassicalChannel X Y) : ℝ :=
  Real.logb 2 (classicalK W)

/-- A finite-dimensional classical-quantum (cq) channel `W : X → D(ℂ^{d_B})`. -/
structure CQChannel (X : Type*) [Fintype X] (dB : ℕ) where
  state : X → DensityMatrix dB

/-! ### 4. Separable Infinite-Dimensional Hilbert-Space EA, SR, and NS Simulators -/

/-- A separable (finite or countably infinite) ancilla Hilbert space `ℓ²(ι)` equipped with a
    faithful trace-1 density operator `ρ = diag(lam)` (`lam i > 0`, `∑' i, lam i = 1`). -/
structure SepDensity where
  ι : Type
  [countable : Countable ι]
  [decEq : DecidableEq ι]
  lam : ι → ℝ
  lam_pos : ∀ i, 0 < lam i
  hasSum_one : HasSum lam 1

attribute [instance] SepDensity.countable SepDensity.decEq

/-- A bounded positive operator `0 ≤ T ≤ I` on `ℓ²(ι)` represented as a continuous linear map. -/
abbrev L2 (ι : Type) := lp (fun _ : ι => ℂ) 2

/-- Positive semidefinite bounded operator `0 ≤ T ≤ I` on `ℓ²(ι)`. -/
structure L2Effect (ι : Type) where
  op : L2 ι →L[ℂ] L2 ι
  isSelfAdjoint : IsSelfAdjoint op
  nonneg : ∀ v : L2 ι, 0 ≤ (@inner ℂ _ _ v (op v)).re
  le_one : ∀ v : L2 ι, (@inner ℂ _ _ v (op v)).re ≤ ‖v‖ ^ 2

/-- Trace of `A * ρ^{1/2} * B * ρ^{1/2}` (or `Tr(Λ ρ_{m,y})`) on `ℓ²(ι)` for `ρ = diag(lam)`. -/
def sepTrace {D : SepDensity} (A : L2 D.ι →L[ℂ] L2 D.ι) : ℂ :=
  ∑' i : D.ι, ((D.lam i : ℝ) : ℂ) *
    @inner ℂ _ _ (lp.single 2 i (1 : ℂ)) (A (lp.single 2 i (1 : ℂ)))

/-- `M`-message EA simulator for a classical channel `W : X → Y` with arbitrary finite- or
    separable infinite-dimensional shared entanglement.
    Bob's steering assemblage `ρ_{m,y} = ρ^{1/2} X_{m,y} ρ^{1/2}` satisfies `0 ≤ X_{m,y} ≤ I`
    and `∑_y X_{m,y} = I` (by Douglas's range-inclusion factorization on `overline{ran(ρ)}`),
    Alice applies input-indexed POVMs `{Λ_{m|x}}` (`∑_m Λ_{m|x} = I`), and the simulated
    transition probabilities are `Q(y|x) = ∑_m Tr(ρ^{1/2} Λ_{m|x} ρ^{1/2} X_{m,y})`. -/
structure ClassicalEASimulator {X Y : Type*} [Fintype X] [Fintype Y] (M : ℕ) where
  anc : SepDensity
  alice : X → Fin M → L2Effect anc.ι
  alice_sum : ∀ x v, ∑ m : Fin M, (alice x m).op v = v
  bob : Fin M → Y → L2Effect anc.ι
  bob_sum : ∀ m v, ∑ y : Y, (bob m y).op v = v
  /-- The induced classical channel `Q(y|x) = ∑_m Tr(ρ^{1/2} Λ_{m|x} ρ^{1/2} X_{m,y})`. -/
  induced : ClassicalChannel X Y
  induced_eq : ∀ x y,
    induced.prob x y =
      ∑ m : Fin M, (∑' i : anc.ι, ∑' j : anc.ι,
        ((Real.sqrt (anc.lam i * anc.lam j) : ℝ) : ℂ) *
        @inner ℂ _ _ (lp.single 2 i (1 : ℂ)) ((alice x m).op (lp.single 2 j (1 : ℂ))) *
        @inner ℂ _ _ (lp.single 2 j (1 : ℂ)) ((bob m y).op (lp.single 2 i (1 : ℂ)))).re

/-- `M`-message SR simulator for a classical channel `W : X → Y`: a finite convex mixture of
    deterministic/local `M`-message strategies (Alice maps `x ↦ m` stochastically, Bob maps `m ↦ y`). -/
structure ClassicalSRSimulator {X Y : Type*} [Fintype X] [Fintype Y] (M : ℕ) where
  numBranches : ℕ
  weights : Fin numBranches → ℝ
  weights_nonneg : ∀ r, 0 ≤ weights r
  weights_sum : ∑ r : Fin numBranches, weights r = 1
  enc : Fin numBranches → ClassicalChannel X (Fin M)
  dec : Fin numBranches → ClassicalChannel (Fin M) Y

/-- The classical channel realized by an SR simulator. -/
def ClassicalSRSimulator.toChannel {X Y : Type*} [Fintype X] [Fintype Y] {M : ℕ}
    (S : ClassicalSRSimulator (X := X) (Y := Y) M) : ClassicalChannel X Y where
  prob := fun x y => ∑ r : Fin S.numBranches, S.weights r *
    ∑ m : Fin M, (S.enc r).prob x m * (S.dec r).prob m y
  nonneg := fun x y => Finset.sum_nonneg fun r _ =>
    mul_nonneg (S.weights_nonneg r) (Finset.sum_nonneg fun m _ =>
      mul_nonneg ((S.enc r).nonneg x m) ((S.dec r).nonneg m y))
  sum_one := fun x => by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ r : Fin S.numBranches,
        ∑ y : Y, ∑ m : Fin M, S.weights r * ((S.enc r).prob x m * (S.dec r).prob m y) = S.weights r := by
      intro r
      rw [Finset.sum_comm]
      calc ∑ m : Fin M, ∑ y : Y, S.weights r * ((S.enc r).prob x m * (S.dec r).prob m y)
          = ∑ m : Fin M, S.weights r * (S.enc r).prob x m * ∑ y : Y, (S.dec r).prob m y := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ m : Fin M, S.weights r * (S.enc r).prob x m := by
            refine Finset.sum_congr rfl fun m _ => by rw [(S.dec r).sum_one m, mul_one]
        _ = S.weights r * ∑ m : Fin M, (S.enc r).prob x m := by rw [Finset.mul_sum]
        _ = S.weights r := by rw [(S.enc r).sum_one x, mul_one]
    rw [Finset.sum_congr rfl fun r _ => h1 r, S.weights_sum]

/-- `M`-message NS simulator for a classical channel `W : X → Y`: `Q(y|x) ≤ M σ(y)`. -/
structure ClassicalNSSimulator {X Y : Type*} [Fintype X] [Fintype Y] (M : ℕ) where
  chan : ClassicalChannel X Y
  sigma : Y → ℝ
  sigma_nonneg : ∀ y, 0 ≤ sigma y
  sigma_sum : ∑ y : Y, sigma y = 1
  ns_dom : ∀ x y, chan.prob x y ≤ (M : ℝ) * sigma y

/-- `M`-message EA simulator for a quantum channel `N : M_{d₁} → M_{d₂}` on arbitrary finite-
    or separable infinite-dimensional shared entanglement (`ℓ²(ι)` with faithful density
    `ρ = diag(lam)`). Alice applies an `M`-outcome POVM `{Λ_m}` on `ℂ^{d₁} ⊗ ℓ²(ι)` (each block
    `(Λ_m)_{a₁, a₂} : ℓ²(ι) →L[ℂ] ℓ²(ι)`), Bob's CPTP maps `D_m : B₀ → B` induce a steering
    assemblage `σ_m = ρ^{1/2} X_m ρ^{1/2}` on `ℓ²(ι) ⊗ ℂ^{d₂}` (`X_m ≽ 0`, `∑_b (X_m)_{b,b} = I`),
    and the induced quantum channel `chan` satisfies
    `(chan(τ))_{b₁,b₂} = ∑_m ∑_{a₁,a₂} τ_{a₁,a₂} Tr(ρ^{1/2} (Λ_m)_{a₂,a₁} ρ^{1/2} (X_m)_{b₁,b₂})`. -/
structure QuantumEASimulator (d₁ d₂ M : ℕ) where
  anc : SepDensity
  alice : Fin M → Fin d₁ → Fin d₁ → (L2 anc.ι →L[ℂ] L2 anc.ι)
  alice_psd : ∀ (m : Fin M) (v : Fin d₁ → L2 anc.ι),
    0 ≤ (∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, @inner ℂ _ _ (v a₁) (alice m a₁ a₂ (v a₂))).re
  alice_sum : ∀ (a₁ a₂ : Fin d₁) (u : L2 anc.ι),
    ∑ m : Fin M, alice m a₁ a₂ u = if a₁ = a₂ then u else 0
  bob : Fin M → Fin d₂ → Fin d₂ → (L2 anc.ι →L[ℂ] L2 anc.ι)
  bob_psd : ∀ (m : Fin M) (v : Fin d₂ → L2 anc.ι),
    0 ≤ (∑ b₁ : Fin d₂, ∑ b₂ : Fin d₂, @inner ℂ _ _ (v b₁) (bob m b₁ b₂ (v b₂))).re
  bob_tp : ∀ (m : Fin M) (u : L2 anc.ι), ∑ b : Fin d₂, bob m b b u = u
  chan : QuantumChannel d₁ d₂
  realizes : ∀ (τ : Matrix (Fin d₁) (Fin d₁) ℂ) (b₁ b₂ : Fin d₂),
    chan.applyMat τ b₁ b₂ =
      ∑ m : Fin M, ∑ a₁ : Fin d₁, ∑ a₂ : Fin d₁, τ a₁ a₂ *
        ∑' i : anc.ι, ∑' j : anc.ι,
          ((Real.sqrt (anc.lam i * anc.lam j) : ℝ) : ℂ) *
          @inner ℂ _ _ (lp.single 2 i (1 : ℂ)) (alice m a₂ a₁ (lp.single 2 j (1 : ℂ))) *
          @inner ℂ _ _ (lp.single 2 j (1 : ℂ)) (bob m b₁ b₂ (lp.single 2 i (1 : ℂ)))

/-- `M`-message NS simulator for a quantum channel `N : M_{d₁} → M_{d₂}`:
    `J_M ≤ M · I_{d₁} ⊗ σ_B` for some `σ_B ∈ D(ℂ^{d₂})`. -/
structure QuantumNSSimulator (d₁ d₂ M : ℕ) where
  chan : QuantumChannel d₁ d₂
  sigma : DensityMatrix d₂
  ns_dom : (((M : ℝ) : ℂ) • kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) sigma.mat - choiMat chan).PosSemidef

/-! ### 5. Optimal Errors and Asymptotic Reliability Exponents -/

/-- Optimal `M`-message EA purified-distance error for a quantum channel. -/
def epsQuantumEA {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : QuantumEASimulator d₁ d₂ M, ε = channelPurifiedDist N S.chan }

/-- Optimal `M`-message EA half-diamond error for a quantum channel. -/
def epsQuantumEADiamond {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : QuantumEASimulator d₁ d₂ M, ε = halfDiamondDist N S.chan }

/-- Optimal `M`-message NS purified-distance error for a quantum channel. -/
def epsQuantumNS {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : QuantumNSSimulator d₁ d₂ M, ε = channelPurifiedDist N S.chan }

/-- Optimal `M`-message NS half-diamond error for a quantum channel. -/
def epsQuantumNSDiamond {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : QuantumNSSimulator d₁ d₂ M, ε = halfDiamondDist N S.chan }

/-- Optimal `M`-message EA purified-distance error for a classical channel. -/
def epsClassicalEA {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : ClassicalEASimulator (X := X) (Y := Y) M,
    ε = classicalChannelPurifiedDist W S.induced }

/-- Optimal `M`-message EA TV-distance error for a classical channel. -/
def epsClassicalEATV {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : ClassicalEASimulator (X := X) (Y := Y) M,
    ε = classicalChannelTVDist W S.induced }

/-- Optimal `M`-message SR purified-distance error for a classical channel. -/
def epsClassicalSR {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : ClassicalSRSimulator (X := X) (Y := Y) M,
    ε = classicalChannelPurifiedDist W S.toChannel }

/-- Optimal `M`-message NS purified-distance error for a classical channel. -/
def epsClassicalNS {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : ClassicalNSSimulator (X := X) (Y := Y) M,
    ε = classicalChannelPurifiedDist W S.chan }

/-- Optimal `M`-message NS TV-distance error for a classical channel. -/
def epsClassicalNSTV {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (M : ℕ) : ℝ :=
  sInf { ε : ℝ | ∃ S : ClassicalNSSimulator (X := X) (Y := Y) M,
    ε = classicalChannelTVDist W S.chan }

/-- Negative log2 of a nonnegative error `ε` in `EReal` (`-log₂ 0 := ⊤`). -/
def negLog2Error (ε : ℝ) : EReal :=
  if ε ≤ 0 then ⊤ else ((-Real.logb 2 ε : ℝ) : EReal)

/-- Exact integer message budget `M_n = ⌊2^{n r}⌋`. -/
def msgBudget (n : ℕ) (r : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((n : ℝ) * r))

/-- Lower asymptotic exponent `liminf_{n → ∞} -(1/n) log₂ ε_n` in `EReal`. -/
def lowerExp (eps : ℕ → ℝ) : EReal :=
  liminf (fun n : ℕ =>
    if n = 0 then (0 : EReal)
    else negLog2Error (eps n) / ((n : ℝ) : EReal)) atTop

/-- Upper asymptotic exponent `limsup_{n → ∞} -(1/n) log₂ ε_n` in `EReal`. -/
def upperExp (eps : ℕ → ℝ) : EReal :=
  limsup (fun n : ℕ =>
    if n = 0 then (0 : EReal)
    else negLog2Error (eps n) / ((n : ℝ) : EReal)) atTop

/-- Lower/upper classical EA, SR, NS reliability exponents at rate `r`. -/
def lowerExpClassicalEA {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  lowerExp (fun n => epsClassicalEA (classicalPower W n) (msgBudget n r))

def upperExpClassicalEA {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  upperExp (fun n => epsClassicalEA (classicalPower W n) (msgBudget n r))

def lowerExpClassicalSR {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  lowerExp (fun n => epsClassicalSR (classicalPower W n) (msgBudget n r))

def upperExpClassicalSR {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  upperExp (fun n => epsClassicalSR (classicalPower W n) (msgBudget n r))

def lowerExpClassicalNS {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  lowerExp (fun n => epsClassicalNS (classicalPower W n) (msgBudget n r))

def upperExpClassicalNS {X Y : Type*} [Fintype X] [Fintype Y]
    (W : ClassicalChannel X Y) (r : ℝ) : EReal :=
  upperExp (fun n => epsClassicalNS (classicalPower W n) (msgBudget n r))

/-- Lower/upper quantum EA and NS reliability exponents at rate `r`. -/
def lowerExpQuantumEA {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : EReal :=
  lowerExp (fun n => epsQuantumEA (channelPower N n) (msgBudget n r))

def upperExpQuantumEA {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : EReal :=
  upperExp (fun n => epsQuantumEA (channelPower N n) (msgBudget n r))

def lowerExpQuantumNS {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : EReal :=
  lowerExp (fun n => epsQuantumNS (channelPower N n) (msgBudget n r))

def upperExpQuantumNS {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (r : ℝ) : EReal :=
  upperExp (fun n => epsQuantumNS (channelPower N n) (msgBudget n r))

/-! ### 6. Benchmark Channel Families -/

/-- `N`-ary classical erasure channel `E_p^{cl, N}` on `Fin N → Option (Fin N)`
    (`none` = erasure symbol `e`, `some x` = transmitted symbol `x`). -/
def classicalErasureChannel (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ClassicalChannel (Fin N) (Option (Fin N)) where
  prob := fun x y => match y with
    | none => p
    | some x' => if x' = x then 1 - p else 0
  nonneg := fun x y => by
    cases y with
    | none => exact hp0
    | some x' => dsimp only; split_ifs <;> linarith
  sum_one := fun x => by
    rw [Fintype.sum_option]
    simp

/-- Shift unitary `X|j⟩ = |j + 1 mod d⟩` on `ℂ^d`. -/
def weylX (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if (j.1 + 1) % d = i.1 then 1 else 0

/-- Clock unitary `Z|j⟩ = e^{2π i j / d} |j⟩` on `ℂ^d`. -/
def weylZ (d : ℕ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun j => Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (d : ℂ))

/-- Weyl unitary `W_{a, b} = X^a Z^b` on `ℂ^d`. -/
def weylU (d : ℕ) (a b : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  weylX d ^ a.1 * weylZ d ^ b.1

/-- Swap operator `F` on `ℂ^d ⊗ ℂ^d`. -/
def swapMat (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  Matrix.of fun p q =>
    if p.1 / d = q.1 % d ∧ p.1 % d = q.1 / d then 1 else 0

/-- Antisymmetric projector `Π_asym = ½ (I - F)` on `ℂ^d ⊗ ℂ^d`. -/
def piAsym (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 - swapMat d)

/-- Symmetric projector `Π_sym = ½ (I + F)` on `ℂ^d ⊗ ℂ^d`. -/
def piSym (d : ℕ) : Matrix (Fin (d * d)) (Fin (d * d)) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (1 + swapMat d)

/-- Werner–Holevo channel action `W_d(ρ) = (Tr(ρ) I_d - ρᵀ) / (d - 1)`. -/
def wernerHolevoApply (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (((d : ℝ) - 1)⁻¹ : ℂ) • (ρ.trace • (1 : Matrix (Fin d) (Fin d) ℂ) - ρᵀ)

/-- `d`-dimensional quantum erasure channel `E_p(ρ) = (1-p) ρ ⊕ p Tr(ρ) |e⟩⟨e|`
    mapping `ℂ^d → ℂ^{d+1}` (index `d` is the erasure state `|e⟩`). -/
def quantumErasureChannel (d : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    QuantumChannel d (d + 1) where
  numKraus := d + 1
  kraus := fun a =>
    if h : a.1 = d then
      Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
        if i.1 = j.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0
    else
      Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
        if i.1 = d ∧ j.1 = a.1 then ((Real.sqrt p : ℝ) : ℂ) else 0
  tracePreserving := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last d).1 = d := rfl
    have hmain : (∑ k : Fin (d + 1),
        star ((if k.1 = i.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0)) *
             (if k.1 = j.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0)) =
        if i = j then ((1 - p : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single i.castSucc]
      · by_cases hij : i = j
        · subst hij; simp only [Fin.val_castSucc, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
          norm_cast; exact Real.mul_self_sqrt (by linarith)
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [hne, hij]
      · intro k _ hk
        have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have heras : (∑ a : Fin d, ∑ k : Fin (d + 1),
        star (if k.1 = d ∧ i.1 = a.1 then ((Real.sqrt p : ℝ) : ℂ) else 0) *
             (if k.1 = d ∧ j.1 = a.1 then ((Real.sqrt p : ℝ) : ℂ) else 0)) =
        if i = j then (p : ℂ) else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single (Fin.last d)]
        · by_cases hij : i = j
          · subst hij; simp only [hlast, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
            norm_cast; exact Real.mul_self_sqrt hp0
          · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
            simp [hne, hij]
        · intro k _ hk
          have hne : k.1 ≠ d := fun h => hk (Fin.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        have hne : i.1 ≠ a.1 := fun h => ha (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsplit : ∀ a : Fin d, (a.castSucc : Fin (d + 1)).1 ≠ d := fun a => Nat.ne_of_lt a.2
    simp only [hlast, ↓reduceDIte, Matrix.of_apply]
    have hsum_cast : (∑ a : Fin d, ∑ k : Fin (d + 1),
        star (dite ((a.castSucc : Fin (d + 1)).1 = d)
          (fun _ => Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
            if i.1 = j.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0)
          (fun _ => Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
            if i.1 = d ∧ j.1 = a.castSucc.1 then ((Real.sqrt p : ℝ) : ℂ) else 0) k i) *
        dite ((a.castSucc : Fin (d + 1)).1 = d)
          (fun _ => Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
            if i.1 = j.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) else 0)
          (fun _ => Matrix.of fun (i : Fin (d + 1)) (j : Fin d) =>
            if i.1 = d ∧ j.1 = a.castSucc.1 then ((Real.sqrt p : ℝ) : ℂ) else 0) k j) =
        if i = j then (p : ℂ) else 0 := by
      rw [← heras]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
      have hne : a.1 ≠ d := Nat.ne_of_lt a.2
      simp [hne]
    rw [hsum_cast, hmain]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; norm_cast; ring
    · simp [hij]

/-- Rank-1 QC measurement channel `M(ρ) = ∑_k Tr(E_k ρ) |k⟩⟨k|` with `E_k = c_k |φ_k⟩⟨φ_k|`. -/
def rank1QCChannel {d K : ℕ} (c : Fin K → ℝ) (φ : Fin K → Fin d → ℂ)
    (hc : ∀ k, 0 ≤ c k)
    (hcompl : ∑ k : Fin K, ((c k : ℝ) : ℂ) • ketBra (φ k) = 1) :
    QuantumChannel d K where
  numKraus := K
  kraus := fun k => Matrix.of fun (a : Fin K) (j : Fin d) =>
    if a = k then ((Real.sqrt (c k) : ℝ) : ℂ) * star (φ k j) else 0
  tracePreserving := by
    ext i j
    have h := congrFun (congrFun hcompl i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.of_apply,
      Matrix.one_apply] at h
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      have hsq : ((Real.sqrt (c k) : ℝ) : ℂ) * ((Real.sqrt (c k) : ℝ) : ℂ) = ((c k : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hc k)]
      calc ((Real.sqrt (c k) : ℝ) : ℂ) * φ k i * (((Real.sqrt (c k) : ℝ) : ℂ) * (starRingEnd ℂ) (φ k j))
          = (((Real.sqrt (c k) : ℝ) : ℂ) * ((Real.sqrt (c k) : ℝ) : ℂ)) * (φ k i * (starRingEnd ℂ) (φ k j)) := by ring
        _ = ((c k : ℝ) : ℂ) * (φ k i * (starRingEnd ℂ) (φ k j)) := by rw [hsq]
        _ = ((c k : ℝ) : ℂ) * (φ k i * star (φ k j)) := rfl
    · intro a _ ha; simp [ha]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Werner–Holevo channel `W_d(ρ) = (Tr(ρ) I_d - ρᵀ) / (d - 1)` (`d ≥ 2`) with explicit
    antisymmetric Kraus operators `K_{i,j} = (|i⟩⟨j| - |j⟩⟨i|) / √(2(d-1))`. -/
def wernerHolevoChannel (d : ℕ) (hd : 2 ≤ d) : QuantumChannel d d where
  numKraus := d * d
  kraus := fun idx =>
    have hdpos : 0 < d := by omega
    let a : Fin d := ⟨idx.1 / d, Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
    let b : Fin d := ⟨idx.1 % d, Nat.mod_lt _ hdpos⟩
    (((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) •
      (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ))
  tracePreserving := by
    ext i j
    have hdpos : 0 < d := by omega
    have hdenom : 0 < (2 : ℝ) * ((d : ℝ) - 1) := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hpair : ∀ (f : Fin (d * d) → ℂ),
        ∑ idx : Fin (d * d), f idx =
        ∑ a : Fin d, ∑ b : Fin d,
          f ⟨a.1 * d + b.1, by
            calc a.1 * d + b.1 < a.1 * d + d := Nat.add_lt_add_left b.2 _
              _ = (a.1 + 1) * d := by ring
              _ ≤ d * d := Nat.mul_le_mul_right d a.2⟩ := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv finProdFinEquiv _ _ fun p => ?_).symm
      congr 1; ext; simp only [finProdFinEquiv_apply_val]; ring
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    rw [hpair]
    have hinv_sq :
        star (((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) =
        (((2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv]
      congr 1
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdenom.le]
    have hterm : ∀ (a b : Fin d),
        (∑ k : Fin d,
          star ((((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) •
            (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k i) *
          ((((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) •
            (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k j)) =
        (((2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹ *
          if a = b then 0 else
            (if b = i ∧ b = j then 1 else 0) + (if a = i ∧ a = j then 1 else 0) := by
      intro a b
      simp only [smul_eq_mul, star_mul']
      have hfactor : ∀ k : Fin d,
          star ((((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹)) *
            star ((Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k i) *
            ((((Real.sqrt (2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹) *
              (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k j) =
          (((2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹ *
            (star ((Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k i) *
              (Matrix.single a b (1 : ℂ) - Matrix.single b a (1 : ℂ)) k j) := by
        intro k
        rw [← hinv_sq]; ring
      simp_rw [hfactor, ← Finset.mul_sum]
      congr 1
      by_cases hab : a = b
      · subst hab; simp
      · simp only [hab, ↓reduceIte, Matrix.sub_apply, Matrix.single]
        have hsum_k : ∑ k : Fin d,
            star ((if a = k ∧ b = i then (1 : ℂ) else 0) - (if b = k ∧ a = i then (1 : ℂ) else 0)) *
                 ((if a = k ∧ b = j then (1 : ℂ) else 0) - (if b = k ∧ a = j then (1 : ℂ) else 0)) =
            (if b = i ∧ b = j then 1 else 0) + (if a = i ∧ a = j then 1 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hb_mem]
          have hrest : ∑ k ∈ (Finset.univ.erase a).erase b,
              star ((if a = k ∧ b = i then (1 : ℂ) else 0) - (if b = k ∧ a = i then (1 : ℂ) else 0)) *
                   ((if a = k ∧ b = j then (1 : ℂ) else 0) - (if b = k ∧ a = j then (1 : ℂ) else 0)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hkb : k ≠ b := (Finset.mem_erase.mp hk).1
            have hka : k ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [Ne.symm hka, Ne.symm hkb]
          rw [hrest, add_zero]
          have h1 : star ((if a = a ∧ b = i then (1 : ℂ) else 0) - (if b = a ∧ a = i then (1 : ℂ) else 0)) *
                    ((if a = a ∧ b = j then (1 : ℂ) else 0) - (if b = a ∧ a = j then (1 : ℂ) else 0)) =
                    if b = i ∧ b = j then 1 else 0 := by
            simp only [Ne.symm hab, false_and, ↓reduceIte, true_and, sub_zero]
            by_cases hbi : b = i <;> by_cases hbj : b = j <;> simp [hbi, hbj]
          have h2 : star ((if a = b ∧ b = i then (1 : ℂ) else 0) - (if b = b ∧ a = i then (1 : ℂ) else 0)) *
                    ((if a = b ∧ b = j then (1 : ℂ) else 0) - (if b = b ∧ a = j then (1 : ℂ) else 0)) =
                    if a = i ∧ a = j then 1 else 0 := by
            simp only [hab, false_and, ↓reduceIte, true_and, zero_sub, star_neg, neg_mul_neg]
            by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj]
          rw [h1, h2]
        exact hsum_k
    have hsimp : ∀ (a b : Fin d),
        (⟨(a.1 * d + b.1) / d, Nat.div_lt_of_lt_mul (by
          have hlt : a.1 * d + b.1 < d * d := by
            calc a.1 * d + b.1 < a.1 * d + d := Nat.add_lt_add_left b.2 _
              _ = (a.1 + 1) * d := by ring
              _ ≤ d * d := Nat.mul_le_mul_right d a.2
          nlinarith)⟩ : Fin d) = a ∧
        (⟨(a.1 * d + b.1) % d, Nat.mod_lt _ hdpos⟩ : Fin d) = b := by
      intro a b
      constructor <;> ext
      · dsimp only; rw [mul_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt b.2, add_zero]
      · dsimp only; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
    trans ((((2 * ((d : ℝ) - 1)) : ℝ) : ℂ)⁻¹ *
          ∑ a : Fin d, ∑ b : Fin d,
            if a = b then (0 : ℂ) else
              (if b = i ∧ b = j then 1 else 0) + (if a = i ∧ a = j then 1 else 0))
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha_eq : (⟨(a.1 * d + b.1) / d, Nat.div_lt_of_lt_mul (by
          have hlt : a.1 * d + b.1 < d * d := by
            calc a.1 * d + b.1 < a.1 * d + d := Nat.add_lt_add_left b.2 _
              _ = (a.1 + 1) * d := by ring
              _ ≤ d * d := Nat.mul_le_mul_right d a.2
          nlinarith)⟩ : Fin d) = a := (hsimp a b).1
      have hb_eq : (⟨(a.1 * d + b.1) % d, Nat.mod_lt _ hdpos⟩ : Fin d) = b := (hsimp a b).2
      dsimp only
      rw [ha_eq, hb_eq]
      exact hterm a b
    by_cases hij : i = j
    · subst hij
      simp only [and_self, ↓reduceIte]
      have hcount : (∑ a : Fin d, ∑ b : Fin d,
          if a = b then (0 : ℂ) else (if b = i then 1 else 0) + (if a = i then 1 else 0)) =
          ((2 * ((d : ℝ) - 1) : ℝ) : ℂ) := by
        have h1 : ∀ a : Fin d, (∑ b : Fin d,
            if a = b then (0 : ℂ) else (if b = i then (1 : ℂ) else 0) + (if a = i then 1 else 0)) =
            if a = i then ((d : ℂ) - 1) else 1 := by
          intro a
          by_cases hai : a = i
          · subst hai
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
            simp only [↓reduceIte, zero_add]
            have hrest : ∑ b ∈ Finset.univ.erase a,
                (if a = b then (0 : ℂ) else (if b = a then (1 : ℂ) else 0) + 1) =
                ∑ _b ∈ Finset.univ.erase a, (1 : ℂ) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              have hba : b ≠ a := (Finset.mem_erase.mp hb).1
              simp [hba, Ne.symm hba]
            rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          · rw [Finset.sum_eq_single i]
            · simp [hai]
            · intro b _ hbi
              by_cases hab : a = b <;> simp [hab, hai, hbi]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
        simp_rw [h1]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        have hrest : ∑ a ∈ Finset.univ.erase i, (if a = i then ((d : ℂ) - 1) else 1) =
            ((d : ℂ) - 1) := by
          have : ∑ a ∈ Finset.univ.erase i, (if a = i then ((d : ℂ) - 1) else 1) =
              ∑ _a ∈ Finset.univ.erase i, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [(Finset.mem_erase.mp ha).1]
          rw [this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hrest]
        push_cast; ring
      rw [hcount]
      have hne : (((2 * ((d : ℝ) - 1)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hdenom.ne'
      exact inv_mul_cancel₀ hne
    · simp only [hij, ↓reduceIte]
      have hzero : (∑ a : Fin d, ∑ b : Fin d,
          if a = b then (0 : ℂ) else
            (if b = i ∧ b = j then (1 : ℂ) else 0) + (if a = i ∧ a = j then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        have h1 : ¬(b = i ∧ b = j) := fun ⟨hbi, hbj⟩ => hij (hbi.symm.trans hbj)
        have h2 : ¬(a = i ∧ a = j) := fun ⟨hai, haj⟩ => hij (hai.symm.trans haj)
        simp [h1, h2]
      rw [hzero, mul_zero]

/-- Qubit amplitude damping Kraus operators `K₀ = diag(1, √(1-γ))`, `K₁ = √γ |0⟩⟨1|`. -/
def ampDampK0 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, ((Real.sqrt (1 - γ) : ℝ) : ℂ)]

def ampDampK1 (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((Real.sqrt γ : ℝ) : ℂ); 0, 0]

/-- Qubit amplitude damping channel `A_γ` (`γ ∈ [0, 1]`). -/
def ampDampChannel (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : QuantumChannel 2 2 where
  numKraus := 2
  kraus := fun a => if a = 0 then ampDampK0 γ else ampDampK1 γ
  tracePreserving := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ampDampK0, ampDampK1, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_cast
    rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt h0]
    ring

end InfoTheory.PaperProofs.QuantumChannelSimulationExponents
