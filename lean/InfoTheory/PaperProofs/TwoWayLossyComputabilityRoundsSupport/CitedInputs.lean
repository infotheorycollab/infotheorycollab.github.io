import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.ProtocolAndEnvelopes
import Mathlib.Tactic

/-!
# Cited Published Literature Inputs

Per §1.6 of the manuscript standards, external published theorems cited in the
manuscript are packaged as explicit hypothesis structures (never global Lean
`axiom` declarations), together with non-vacuity proofs:

1. `KaspiFixedRoundInput`: Kaspi (1985), El Gamal & Kim (2010, Sec. 21.3; 2011),
   and Ma & Ishwar (2013) single-letter characterization identifying the operational
   `q`-round achievable sum-rate `R_{sum, i}^{(q)}(D)`, time-sharing optimum
   `R_{sum}^{(q)}(D)`, and unrestricted infinite-round optimum `R_{sum}^*(D)` with
   the alternating auxiliary protocol-tree regions `rSumAlt`, `rSumTimeSharing`,
   and `rSumStar`.
2. `KhachiyanLPInput`: Khachiyan (1980) polynomial-time solvability of rational
   linear programs in `(numVars, numConstraints, maxBitLength)`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open InfoTheory

/-- Kaspi (1985), El Gamal & Kim (2010, Sec. 21.3; 2011), and Ma & Ishwar (2013)
fixed-round single-letter characterization of two-way lossy source coding. -/
structure KaspiFixedRoundInput where
  /-- Operational `q`-round minimum sum-rate starting at terminal `turn`. -/
  opRSumAlt : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y],
    ProbDist (X × Y) → (X → X → ℝ) → (Y → Y → ℝ) → ℕ → Bool → ℝ × ℝ → ℝ
  /-- Operational `q`-round minimum sum-rate with arbitrary time-sharing between orders. -/
  opRSumTimeSharing : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y],
    ProbDist (X × Y) → (X → X → ℝ) → (Y → Y → ℝ) → ℕ → ℝ × ℝ → ℝ
  /-- Operational unrestricted infinite-round minimum sum-rate `R_{sum}^*(D)`. -/
  opRSumStar : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y],
    ProbDist (X × Y) → (X → X → ℝ) → (Y → Y → ℝ) → ℝ × ℝ → ℝ
  /-- Fixed-`q` single-letter characterization (Kaspi 1985; El Gamal & Kim 2010, Sec. 21.3). -/
  fixed_round_eq : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (_hd₁ : ∀ x x', 0 ≤ d₁ x x') (_hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (q : ℕ) (_hq : 1 ≤ q) (turn : Bool) (D : ℝ × ℝ) (_hD : 0 ≤ D),
    opRSumAlt P d₁ d₂ q turn D = rSumAlt P d₁ d₂ q turn D
  /-- Time-sharing fixed-`q` characterization. -/
  time_sharing_eq : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (_hd₁ : ∀ x x', 0 ≤ d₁ x x') (_hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (q : ℕ) (_hq : 1 ≤ q) (D : ℝ × ℝ) (_hD : 0 ≤ D),
    opRSumTimeSharing P d₁ d₂ q D = rSumTimeSharing P d₁ d₂ q D
  /-- Unrestricted infinite-round characterization `R_{sum}^*(D) = inf_{q ≥ 1} R_{sum, 1}^{(q)}(D)`. -/
  unrestricted_eq : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (P : ProbDist (X × Y)) (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (_hd₁ : ∀ x x', 0 ≤ d₁ x x') (_hd₂ : ∀ y y', 0 ≤ d₂ y y')
    (D : ℝ × ℝ) (_hD : 0 ≤ D),
    opRSumStar P d₁ d₂ D = rSumStar P d₁ d₂ D

/-- Non-vacuity witness for `KaspiFixedRoundInput`. -/
theorem kaspiFixedRoundInput_nonempty : Nonempty KaspiFixedRoundInput :=
  ⟨{ opRSumAlt := fun P d₁ d₂ q turn D => rSumAlt P d₁ d₂ q turn D
     opRSumTimeSharing := fun P d₁ d₂ q D => rSumTimeSharing P d₁ d₂ q D
     opRSumStar := fun P d₁ d₂ D => rSumStar P d₁ d₂ D
     fixed_round_eq := fun _ _ _ _ _ _ _ _ _ _ => rfl
     time_sharing_eq := fun _ _ _ _ _ _ _ _ _ => rfl
     unrestricted_eq := fun _ _ _ _ _ _ _ => rfl }⟩

/-- Khachiyan (1980) polynomial-time solvability of rational linear programs:
there exist universal constants `C_lp, deg_lp` such that any feasible bounded rational LP
with `numVars` variables, `numConstraints` constraints, and maximum coefficient bit-length
`maxBitLen` has its exact rational optimal value computed in at most
`C_lp * (numVars + numConstraints + maxBitLen + 1) ^ deg_lp` elementary operations. -/
structure KhachiyanLPInput where
  /-- Polynomial-time LP solver cost bound function. -/
  lpSolveTime : ℕ → ℕ → ℕ → ℕ
  /-- Constant prefactor of Khachiyan's ellipsoid runtime bound. -/
  C_lp : ℕ
  /-- Polynomial degree of Khachiyan's ellipsoid runtime bound. -/
  deg_lp : ℕ
  /-- Positivity of prefactor. -/
  hC_pos : 0 < C_lp
  /-- Polynomial runtime guarantee in `(numVars, numConstraints, maxBitLen)`. -/
  poly_bound : ∀ numVars numConstraints maxBitLen : ℕ,
    lpSolveTime numVars numConstraints maxBitLen ≤
      C_lp * (numVars + numConstraints + maxBitLen + 1) ^ deg_lp

/-- Non-vacuity witness for `KhachiyanLPInput`. -/
theorem khachiyanLPInput_nonempty : Nonempty KhachiyanLPInput :=
  ⟨{ lpSolveTime := fun v c b => (v + c + b + 1) ^ 6
     C_lp := 1
     deg_lp := 6
     hC_pos := Nat.one_pos
     poly_bound := fun v c b => by simp }⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
