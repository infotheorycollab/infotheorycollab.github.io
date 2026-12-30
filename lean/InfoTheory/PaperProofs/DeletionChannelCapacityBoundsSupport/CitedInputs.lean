import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.Basics
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.CoarseZero

/-!
# Cited External Literature Inputs

Packages published external literature and textbook theorems cited in `main.tex` as explicit
hypothesis structures (never custom axioms), so that every theorem in `DeletionChannelCapacityBounds`
passes Lean's standard-axiom check (`[propext, Classical.choice, Quot.sound]`).

1. `MitzenmacherDrinea2006`: Mitzenmacher & Drinea (IEEE T-IT 2006), `F(p) ≥ p / 9` for `p ∈ [0, 1]`.
2. `KanoriaMontanari2013`: Kanoria & Montanari (IEEE T-IT 2013, Thm. 1.1), small-`d` expansion of
   `C(d) = 1 + d log₂ d - A₁ d + A₂ d² + O(d^{3-ε})`.
3. `DoobMaximalBernoulli`: Standard textbook Doob `L²` and `L⁴` maximal inequalities for centered
   i.i.d. Bernoulli partial sums `R_i = ∑_{j ≤ i} (D_j - p)` (Doob 1953).
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open InfoTheory

/-- Published lower bound of Mitzenmacher & Drinea (*IEEE T-IT*, 2006):
`F(p) = C(1 - p) ≥ p / 9` for all `p ∈ [0, 1]`. -/
structure MitzenmacherDrinea2006 : Prop where
  lower_bound : ∀ p ∈ Set.Icc (0 : ℝ) 1, p / 9 ≤ F p

/-- Published small-`d` capacity expansion of Kanoria & Montanari
(*IEEE T-IT*, 2013, Theorem 1.1):
`|C(d) - (1 + d log₂ d - A₁ d + A₂ d²)| ≤ κ d^{3 - ε}` on `(0, δ]`. -/
structure KanoriaMontanari2013 where
  A₁ : ℝ
  A₂ : ℝ
  ε : ℝ
  κ : ℝ
  δ : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  hκ : 0 ≤ κ
  hδ : 0 < δ
  expansion : ∀ d ∈ Set.Ioc 0 δ,
    |binaryDeletionCapacity d - kmPhi A₁ A₂ d| ≤ κ * d ^ (3 - ε)

/-- Standard textbook Doob `L²` and `L⁴` maximal inequalities (Doob 1953) for centered
i.i.d. `Bern(p)` partial sums `R_i(D) = ∑_{j < i} (1_{D_j} - p)` over `Fin n → Bool`. -/
structure DoobMaximalBernoulli : Prop where
  l2_maximal : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∑ D : Fin n → Bool, maskWeight p D *
      (Finset.univ.sup' (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
        (fun i => |∑ j : Fin n, if j.1 < i.1 then ((if D j then (1 : ℝ) else 0) - p) else 0|)) ^ 2 ≤
      4 * (n : ℝ) * p * (1 - p)
  l4_maximal : ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∑ D : Fin n → Bool, maskWeight p D *
      (Finset.univ.sup' (⟨0, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
        (fun i => |∑ j : Fin n, if j.1 < i.1 then ((if D j then (1 : ℝ) else 0) - p) else 0|)) ^ 4 ≤
      (4 / 3 : ℝ) ^ 4 * (3 * ((n : ℝ) * p * (1 - p)) ^ 2 + (n : ℝ) * p * (1 - p))

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
