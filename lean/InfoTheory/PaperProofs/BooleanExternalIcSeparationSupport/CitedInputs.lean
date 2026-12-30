import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.EfronStein
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.HiddenLayers
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Published theorems used as explicit hypotheses. Nothing in this file is assumed as an axiom:
each statement is a named proposition that appears as a hypothesis of the results using it. -/

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

open InfoTheory

/-- The inequality of `GlobalLevelInequality` for given constants `C` and `b₀`. -/
def GlobalLevelBound (C b₀ : ℝ) : Prop :=
  ∀ (Ω n : Type) [Fintype Ω] [Fintype n] [DecidableEq n]
    (ν : ProbDist Ω) (f : (n → Ω) → ℝ) (r : ℝ) (d : ℕ),
    (∀ u, f u = 0 ∨ f u = 1) → 1 < r → 1 ≤ d →
    (d : ℝ) ≤ 1 / 4 * Real.logb b₀ (1 / prodMean ν f) →
    (∀ T : Finset n, T.card ≤ d → ∀ t : n → Ω,
      restrictedMean ν T t f ≤ r ^ T.card * prodMean ν f) →
    prodMean ν (fun u => levelPart ν d f u ^ 2) ≤
      prodMean ν f ^ 2 * (C * r ^ 2 * Real.logb b₀ (1 / prodMean ν f) / d) ^ d

/-- **Cited theorem.** N. Keller, N. Lifshitz and O. Marcus, *Sharp hypercontractivity for global
functions*, arXiv:2307.01356v2, Theorem 1.4 (version read), J. Eur. Math. Soc.: the sharp level-`d`
inequality for `r`-global `{0,1}`-valued functions on an arbitrary finite product space. The
constant and the logarithm base do not depend on the space, the dimension, `r` or `d`. -/
def GlobalLevelInequality : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ b₀ : ℝ, 1 < b₀ ∧ GlobalLevelBound C b₀

/-- **Cited theorem.** A. Ganor, G. Kol and R. Raz, *Exponential separation of communication and
external information*, ECCC TR15-088 (report of May 2015, version read), Theorem 1
with the game of Section 2; journal version SIAM J. Comput. 50(3), 2021. The report defines the
goal as "to output the same leaf `v`, such that `v` is consistent with both `x` and `y`", with
each player returning its own output, for the tree of height `hiddenHeight k` and all sufficiently
large `k`. For some input distribution every protocol with shared randomness and communication at
most `2^k` succeeds with probability at most `2^{-k}`. Private coins are absent here, as in the
report; `SearchProtocol.publicize_success` reduces them to shared randomness. -/
def HiddenLayersHardness : Prop :=
  ∃ k₁ : ℕ, 1 ≤ k₁ ∧ ∀ k : ℕ, k₁ ≤ k →
    ∃ η : ProbDist (AliceInput k (hiddenHeight k) × BobInput k (hiddenHeight k)),
      ∀ (Pub : Type) [Fintype Pub] (D : ℕ)
        (σ : SearchProtocol (AliceInput k (hiddenHeight k)) (BobInput k (hiddenHeight k))
          (Leaf k (hiddenHeight k)) D Pub Unit Unit),
        D ≤ 2 ^ k → σ.success η (validLeaves k (hiddenHeight k)) ≤ ((2 : ℝ) ^ k)⁻¹

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
