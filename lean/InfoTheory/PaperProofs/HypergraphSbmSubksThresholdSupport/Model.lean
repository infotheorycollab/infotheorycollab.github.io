import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.BernoulliProduct
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.FiniteEntropy
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! The sparse assortative hypergraph block model, estimators and weak recovery. -/

open Finset BigOperators Filter

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

/-- A hypergraph on `n` vertices, as its set of hyperedges. -/
abbrev Hypergraph (n : ℕ) := Finset (Finset (Fin n))

variable {n q d : ℕ}

/-- Number of vertices with label `r`. -/
def classSize (σ : Fin n → Fin q) (r : Fin q) : ℕ := (univ.filter fun v => σ v = r).card

/-- Exact balance: class sizes differ by at most one. -/
def Balanced (σ : Fin n → Fin q) : Prop := ∀ r r', classSize σ r ≤ classSize σ r' + 1

instance (σ : Fin n → Fin q) : Decidable (Balanced σ) := by unfold Balanced; infer_instance

/-- The set `Ω_{n,q}` of balanced labelings. -/
def balancedLabelings (n q : ℕ) : Finset (Fin n → Fin q) := univ.filter Balanced

/-- The candidate hyperedges, all `d`-element vertex sets. -/
def slots (n d : ℕ) : Hypergraph n := powersetCard d univ

/-- All vertices of `e` have the same label. -/
def Monochromatic (σ : Fin n → Fin q) (e : Finset (Fin n)) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, σ u = σ v

instance (σ : Fin n → Fin q) (e : Finset (Fin n)) : Decidable (Monochromatic σ e) := by
  unfold Monochromatic; infer_instance

/-- Edge probability `x` inside a class and `y` otherwise. -/
def edgeProb (x y : ℝ) (σ : Fin n → Fin q) (e : Finset (Fin n)) : ℝ :=
  if Monochromatic σ e then x else y

/-- `N = C(n - 1, d - 1)`, the number of candidate hyperedges at a vertex. -/
def slotDegree (n d : ℕ) : ℝ := ((n - 1).choose (d - 1) : ℕ)

/-- Conditional law of the hypergraph given the labels, with edge probabilities `x`, `y`. -/
def condLaw (d : ℕ) (x y : ℝ) (σ : Fin n → Fin q) (G : Hypergraph n) : ℝ :=
  edgeWeight (slots n d) (edgeProb x y σ) G

/-- Joint law of the uniform balanced labels and the hypergraph. -/
noncomputable def jointLaw (d : ℕ) (x y : ℝ) (G : Hypergraph n) (σ : Fin n → Fin q) : ℝ :=
  if Balanced σ then condLaw d x y σ G / (balancedLabelings n q).card else 0

/-- Expectation over labels and hypergraph. -/
noncomputable def modelExp (q d : ℕ) (x y : ℝ) (F : (Fin n → Fin q) → Hypergraph n → ℝ) : ℝ :=
  (∑ σ ∈ balancedLabelings n q, edgeExp (slots n d) (edgeProb x y σ) (F σ)) /
    (balancedLabelings n q).card

/-- Conditional entropy `H(σ | G)` in nats. -/
noncomputable def labelEntropy (n q d : ℕ) (x y : ℝ) : ℝ :=
  ∑ G ∈ (slots n d).powerset, weightEntropy (jointLaw (n := n) (q := q) d x y G)

/-- Alignment overlap of an estimate, maximized over relabelings. -/
noncomputable def overlap (τ σ : Fin n → Fin q) : ℝ :=
  (univ : Finset (Equiv.Perm (Fin q))).sup' univ_nonempty
    (fun π => ((univ.filter fun v => τ v = π (σ v)).card : ℝ) / n)

/-- A possibly randomized estimator: a law on labelings for each hypergraph. -/
structure Estimator (n q : ℕ) where
  law : Hypergraph n → (Fin n → Fin q) → ℝ
  nonneg : ∀ G τ, 0 ≤ law G τ
  sum_one : ∀ G, ∑ τ, law G τ = 1

/-- Expected overlap under edge probabilities `x`, `y`. -/
noncomputable def expectedOverlap (d : ℕ) (x y : ℝ) (T : Estimator n q) : ℝ :=
  modelExp q d x y fun σ G => ∑ τ, T.law G τ * overlap τ σ

/-- Weak recovery in `HSBM(n, d, q, a, b)` (Definition 1). -/
def WeakRecovery (d q : ℕ) (a b : ℝ) : Prop :=
  ∃ δ > 0, ∃ T : ∀ n, Estimator n q,
    1 / (q : ℝ) + δ ≤ liminf (fun n =>
      expectedOverlap d (a / slotDegree n d) (b / slotDegree n d) (T n)) atTop

theorem jointLaw_nonneg {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    {G : Hypergraph n} (hG : G ⊆ slots n d) (σ : Fin n → Fin q) :
    0 ≤ jointLaw d x y G σ := by
  unfold jointLaw
  split_ifs
  · refine div_nonneg (edgeWeight_nonneg ?_ ?_ hG) (Nat.cast_nonneg _) <;>
      · intro e _; unfold edgeProb; split_ifs <;> assumption
  · exact le_rfl

theorem modelExp_eq_sum (x y : ℝ) (F : (Fin n → Fin q) → Hypergraph n → ℝ) :
    modelExp q d x y F = ∑ G ∈ (slots n d).powerset, ∑ σ, jointLaw d x y G σ * F σ G := by
  unfold modelExp edgeExp jointLaw condLaw balancedLabelings
  rw [Finset.sum_div, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs with h
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun G _ => by ring
  · simp

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
