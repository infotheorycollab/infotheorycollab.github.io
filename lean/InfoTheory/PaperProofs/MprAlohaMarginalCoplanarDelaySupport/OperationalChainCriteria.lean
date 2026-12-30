import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import Lean.Util.CollectAxioms

/-! Countable Markov-chain criteria for state-dependent Foster drift and convergence. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-- The distribution of the Markov chain after a deterministic number of steps. -/
def mprKernelIterate {S : Type*} (K : S → PMF S) (x : S) : ℕ → PMF S
  | 0 => PMF.pure x
  | n + 1 => (mprKernelIterate K x n).bind K

/-- The first strictly positive visit to (B) exceeds (n) with this probability. -/
def mprAvoidTail {S : Type*} (K : S → PMF S) (B : Set S) : ℕ → S → ℝ≥0∞
  | 0, _ => 1
  | n + 1, x => by
    classical
    exact ∑' y, K x y * (if y ∈ B then 0 else mprAvoidTail K B n y)

/-- Finite expected first positive visit times from every state, bounded
uniformly on the recurrent set. -/
structure MprFiniteReturn {S : Type*} (K : S → PMF S) (B : Set S) : Prop where
  finite_mean : ∀ x, (∑' n, mprAvoidTail K B n x) < ∞
  bounded_mean : ∃ M : ℝ≥0, ∀ x ∈ B, (∑' n, mprAvoidTail K B n x) ≤ M

/-- Foss–Konstantopoulos, JORSJ 47(4), 2004, Theorem 1. The hypotheses
encode the all-state drift and (L1)–(L4) of the published theorem. -/
def MprStateDependentFoster : Prop :=
  ∀ {S : Type} [Countable S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    (K : S → PMF S) (V H : S → ℝ) (g : S → ℕ),
    (∀ x, 0 ≤ V x) → (∀ R : ℝ, ∃ x, R < V x) → (∀ x, 0 < g x) →
    (∃ c, ∀ x, c ≤ H x) →
    (∃ R c : ℝ, 0 < c ∧ ∀ x, R < V x → c ≤ H x) →
    (∀ R : ℝ, ∃ m : ℕ, ∀ x, V x ≤ R → g x ≤ m) →
    (∃ R c : ℝ, 0 < c ∧ ∀ x, R < V x → (g x : ℝ) ≤ c * H x) →
    (∀ x, Integrable V (mprKernelIterate K x (g x)).toMeasure) →
    (∀ x, (∫ y, V y ∂(mprKernelIterate K x (g x)).toMeasure) - V x ≤ -H x) →
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R > R₀, MprFiniteReturn K {x | V x ≤ R}

/-- The finite-set recurrence transfer and the countable aperiodic Markov
chain convergence theorem, in pointwise-PMF form. The reachable class from
the origin is closed and irreducible under the stated accessibility. -/
def MprCountableAperiodicConvergence : Prop :=
  ∀ {S : Type} [Countable S] (K : S → PMF S) (o : S) (B : Set S),
    B.Finite → MprFiniteReturn K B →
    (∀ x, Relation.ReflTransGen (fun x y => y ∈ (K x).support) x o) →
    o ∈ (K o).support →
    ∃ π : PMF S, ∀ y, Tendsto (fun n => (mprKernelIterate K o n y).toReal) atTop
      (𝓝 (π y).toReal)

open Lean Elab Command in
run_cmd do
  for n in #[``mprKernelIterate, ``mprAvoidTail, ``MprStateDependentFoster,
      ``MprCountableAperiodicConvergence] do
    let extra := (← Lean.collectAxioms n).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
