import InfoTheory.Bridge.Quantum
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Channels, LOCC protocols, resources and simulation costs

All index types are finite. A vector of `ℂ^A ⊗ ℂ^B` is represented by its coefficient matrix
`Ψ : Matrix A B ℂ`, so that its reduced state on `A` is `Ψ * Ψᴴ`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.QubitLocc

/-- A quantum channel from `ℂ^A` to `ℂ^B`, given by a finite Kraus representation. -/
structure Chan (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] : Type 1 where
  κ : Type
  [fin : Fintype κ]
  K : κ → Matrix B A ℂ
  tp : ∑ i, (K i)ᴴ * K i = 1

attribute [instance] Chan.fin

section
variable {A B R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype R] [DecidableEq R]

/-- The action `N(X)`. -/
def Chan.app (N : Chan A B) (X : Matrix A A ℂ) : Matrix B B ℂ :=
  ∑ i, N.K i * X * (N.K i)ᴴ

/-- The action `(id_R ⊗ N)(X)`. -/
def Chan.ext (N : Chan A B) (X : Matrix (R × A) (R × A) ℂ) : Matrix (R × B) (R × B) ℂ :=
  ∑ i, ((1 : Matrix R R ℂ) ⊗ₖ N.K i) * X * ((1 : Matrix R R ℂ) ⊗ₖ N.K i)ᴴ

/-- Two channels are equal as maps. -/
def Chan.Same (N M : Chan A B) : Prop := ∀ X, N.app X = M.app X

/-- The unnormalized Choi matrix. -/
def Chan.choi (N : Chan A B) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => ∑ i, N.K i p.2 p.1 * star (N.K i q.2 q.1)

/-- Squared Euclidean norm of a coefficient matrix. -/
noncomputable def hs {A B : Type} [Fintype A] [Fintype B] (M : Matrix A B ℂ) : ℝ := ∑ a, ∑ b, ‖M a b‖ ^ 2

/-- The operator `|Ψ⟩⟨Ψ|`. -/
def proj {A B : Type} (M : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p q => M p.1 p.2 * star (M q.1 q.2)

/-- A density matrix. -/
def IsState {A : Type} [Fintype A] (ρ : Matrix A A ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

end

section norm
open scoped Matrix.Norms.L2Operator

/-- The largest squared singular value of `Ψ`, that is, the largest squared Schmidt coefficient
of the vector with coefficient matrix `Ψ` (the largest eigenvalue of `Ψ Ψᴴ`). -/
noncomputable def lamMax {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (M : Matrix A B ℂ) : ℝ := ‖M‖ ^ 2

end norm

/-- Von Neumann entropy (bits) of a Hermitian matrix with an arbitrary finite index type. -/
noncomputable def vN {A : Type} [Fintype A] (X : Matrix A A ℂ) : ℝ :=
  matEntropy (X.submatrix (Fintype.equivFin A).symm (Fintype.equivFin A).symm)

/-- Convex roof of a function of pure bipartite states: the infimum of the average over all
finite pure-state ensembles of `σ`. -/
noncomputable def roof {A B : Type} [Fintype A] [Fintype B] (e : Matrix A B ℂ → ℝ)
    (σ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (ψ : Fin m → Matrix A B ℂ),
    (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧ (∀ k, hs (ψ k) = 1) ∧
    σ = ∑ k, (p k : ℂ) • proj (ψ k) ∧ r = ∑ k, p k * e (ψ k)}

/-- Convex roof `G` of the tail `1 - λ_max`. -/
noncomputable def tailRoof {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (σ : Matrix (A × B) (A × B) ℂ) : ℝ := roof (fun M => 1 - lamMax M) σ

/-- Entanglement of formation `E_F`. -/
noncomputable def EF {A B : Type} [Fintype A] [Fintype B]
    (σ : Matrix (A × B) (A × B) ℂ) : ℝ := roof (fun M => vN (M * Mᴴ)) σ

section channel
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The channel tail parameter: supremum of `G` over all inputs with any finite reference. -/
noncomputable def chanTail (N : Chan A B) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × A) (Fin n × A) ℂ),
    IsState ρ ∧ r = tailRoof (N.ext ρ)}

/-- The channel entanglement of formation, over all inputs with any finite reference. -/
noncomputable def chanEF (N : Chan A B) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × A) (Fin n × A) ℂ),
    IsState ρ ∧ r = EF (N.ext ρ)}

end channel

/-- Finite-round LOCC protocols taking a system `A : B` to `A' : B'`. In each round one party
applies a complete family of Kraus operators to the whole local system and broadcasts the outcome,
and the rest of the protocol may depend on that outcome. The new local dimension may too.
Coarse-grained measurements, local channels and discarding are obtained by not using an outcome. -/
inductive Locc (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B'] :
    (A B : Type) → [Fintype A] → [DecidableEq A] → [Fintype B] → [DecidableEq B] → Type 1
  | done : Locc A' B' A' B'
  | alice {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ)
      (X : Fin m → Type) [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
      (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
      (next : ∀ k, Locc A' B' (X k) B) : Locc A' B' A B
  | bob {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (m : ℕ)
      (X : Fin m → Type) [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
      (K : ∀ k, Matrix (X k) B ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
      (next : ∀ k, Locc A' B' A (X k)) : Locc A' B' A B

namespace Locc
variable {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

/-- Complete measurement records of a protocol. -/
def Leaf : {A B : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] → [DecidableEq B] →
    Locc A' B' A B → Type
  | _, _, _, _, _, _, .done => Unit
  | _, _, _, _, _, _, @alice _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ next =>
      Σ k : Fin m, (next k).Leaf
  | _, _, _, _, _, _, @bob _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ next =>
      Σ k : Fin m, (next k).Leaf

noncomputable instance leafFintype : {A B : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] →
    [DecidableEq B] → (P : Locc A' B' A B) → Fintype P.Leaf
  | _, _, _, _, _, _, .done => by unfold Leaf; infer_instance
  | _, _, _, _, _, _, @alice _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ next => by
      haveI := fun k => leafFintype (next k)
      unfold Leaf; infer_instance
  | _, _, _, _, _, _, @bob _ _ _ _ _ _ _ _ _ _ _ _ m _ _ _ _ _ next => by
      haveI := fun k => leafFintype (next k)
      unfold Leaf; infer_instance

/-- Alice's accumulated Kraus operator on a record. -/
def opA : {A B : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] → [DecidableEq B] →
    (P : Locc A' B' A B) → P.Leaf → Matrix A' A ℂ
  | _, _, _, _, _, _, .done => fun _ => 1
  | _, _, _, _, _, _, @alice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K _ next =>
      fun l => (next l.1).opA l.2 * K l.1
  | _, _, _, _, _, _, @bob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next =>
      fun l => (next l.1).opA l.2

/-- Bob's accumulated Kraus operator on a record. -/
def opB : {A B : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] → [DecidableEq B] →
    (P : Locc A' B' A B) → P.Leaf → Matrix B' B ℂ
  | _, _, _, _, _, _, .done => fun _ => 1
  | _, _, _, _, _, _, @alice _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ next =>
      fun l => (next l.1).opB l.2
  | _, _, _, _, _, _, @bob _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K _ next =>
      fun l => (next l.1).opB l.2 * K l.1

/-- The operation implemented by the protocol: `X ↦ ∑ (A_l ⊗ B_l) X (A_l ⊗ B_l)ᴴ`. -/
noncomputable def app {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Locc A' B' A B) (X : Matrix (A × B) (A × B) ℂ) : Matrix (A' × B') (A' × B') ℂ :=
  ∑ l : P.Leaf, (P.opA l ⊗ₖ P.opB l) * X * (P.opA l ⊗ₖ P.opB l)ᴴ

/-- One-way protocols from Alice to Bob: one measurement by Alice, one correction by Bob. -/
def OneWay {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Locc A' B' A B) : Prop :=
  ∃ (m : ℕ) (K : Fin m → Matrix A' A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1)
    (n : ℕ) (L : Fin m → Fin n → Matrix B' B ℂ) (hL : ∀ k, ∑ j, (L k j)ᴴ * L k j = 1),
    P = .alice m (fun _ => A') K hK fun k => .bob n (fun _ => B') (L k) (hL k) fun _ => .done

end Locc

section simulation
variable {A D A' B' : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']

/-- The joint operator `σ_A ⊗ ω_{A'B'}`, regrouped as `(A A') : B'`. -/
def withResource (σ : Matrix A A ℂ) (ω : Matrix (A' × B') (A' × B') ℂ) :
    Matrix ((A × A') × B') ((A × A') × B') ℂ :=
  Matrix.of fun p q => σ p.1.1 q.1.1 * ω (p.1.2, p.2) (q.1.2, q.2)

/-- `P` simulates one use of `N` exactly from the resource `ω`: Alice holds the input and `A'`,
Bob holds `B'` and ends with the output, and Alice keeps nothing. Equality is as linear maps. -/
def Simulates (P : Locc Unit D (A × A') B') (ω : Matrix (A' × B') (A' × B') ℂ)
    (N : Chan A D) : Prop :=
  ∀ σ : Matrix A A ℂ, ∀ d d' : D, P.app (withResource σ ω) ((), d) ((), d') = N.app σ d d'

/-- Exact one-use pure-resource cost `P(N)`. -/
noncomputable def pureCost (N : Chan A D) : ℝ :=
  sInf {r : ℝ | ∃ (A₀ B₀ : Type) (_ : Fintype A₀) (_ : DecidableEq A₀) (_ : Fintype B₀)
    (_ : DecidableEq B₀) (Φ : Matrix A₀ B₀ ℂ), hs Φ = 1 ∧
    (∃ P : Locc Unit D (A × A₀) B₀, Simulates P (proj Φ) N) ∧ r = vN (Φ * Φᴴ)}

/-- Exact one-use mixed-resource formation cost `M(N)`. -/
noncomputable def mixedCost (N : Chan A D) : ℝ :=
  sInf {r : ℝ | ∃ (A₀ B₀ : Type) (_ : Fintype A₀) (_ : DecidableEq A₀) (_ : Fintype B₀)
    (_ : DecidableEq B₀) (ω : Matrix (A₀ × B₀) (A₀ × B₀) ℂ), IsState ω ∧
    (∃ P : Locc Unit D (A × A₀) B₀, Simulates P ω N) ∧ r = EF ω}

end simulation

end InfoTheory.PaperProofs.QubitLocc
