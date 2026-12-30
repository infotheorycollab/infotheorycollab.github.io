import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.MatchingOptima

/-! Finite expectation of the deterministic collision defect bound. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

open SimpleGraph

noncomputable section

/-- A fixed neighbor is an active leaf with this probability. -/
def fadingLeafProbability (p : ℝ) : ℝ := p * (1 - p)^3

/-- The collision-aware upper polynomial in Theorem 3(a). -/
def fadingUpperBound (p : ℝ) : ℝ :=
  let q := fadingLeafProbability p
  (1 - (1 - p)^4 - (4*q - 1 + (1 - q)^4)) / 2 -
    (34*p^4*(1-p)^12 + 16*p^4*(1-p)^11) / 2 - 2*p^6*(1-p)^11

/-- The pendant-leaf and isolated-square lower polynomial. -/
def fadingLeafSquareBound (p : ℝ) : ℝ :=
  1 - (1 - fadingLeafProbability p)^4 - 2*p*(1-p)^6 + 2*p^4*(1-p)^8

/-- The all-row stripe-fallback lower polynomial. -/
def fadingStripeBound (p : ℝ) : ℝ := p / 2 + p*(1-p)^2*(1-p^2)^2 / 2

/-- A finite weighted sum models the expectation under a law of bond states. -/
def fadingExpectation {Ω : Type*} [Fintype Ω] (mass Z : Ω → ℝ) : ℝ :=
  ∑ ω, mass ω * Z ω

variable {Ω V : Type*} [Fintype Ω] [Fintype V] [DecidableEq V]

variable (graph : Ω → SimpleGraph V) [∀ ω, DecidableRel (graph ω).Adj]

/-- Summing the deterministic inequality against any normalized finite law
separates the expected isolated, excess-leaf, path, and cycle charges. -/
theorem fadingExpectation_collision_defect (mass : Ω → ℝ)
    (hmass : ∀ ω, 0 ≤ mass ω) (hnorm : ∑ ω, mass ω = 1) :
    fadingExpectation mass (fun ω => (collisionMatchingNumber (graph ω) : ℝ)) ≤
      ((Fintype.card V : ℝ) -
        fadingExpectation mass (fun ω => ((isolatedVertices (graph ω)).card : ℝ)) -
        fadingExpectation mass (fun ω =>
          (↑(∑ v, ((adjacentLeaves (graph ω) v).card - 1) : ℕ) : ℝ)) -
        fadingExpectation mass (fun ω => ((shapeComponents (graph ω) (pathGraph 5)).card : ℝ))) / 2 -
        fadingExpectation mass (fun ω => ((shapeComponents (graph ω) (cycleGraph 6)).card : ℝ)) := by
  classical
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (collisionMatchingNumber_defect (graph ω)) (hmass ω)
  simp only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    hnorm, one_mul] at hsum
  exact hsum

/-- Theorem 3(a)'s upper polynomial follows from the indicated exact local
moments and the rectangular six-cycle lower moment. -/
theorem fadingExpectation_le_upperBound [Nonempty V] (mass : Ω → ℝ)
    (hmass : ∀ ω, 0 ≤ mass ω) (hnorm : ∑ ω, mass ω = 1) (p : ℝ)
    (hisol : fadingExpectation mass (fun ω => ((isolatedVertices (graph ω)).card : ℝ)) =
      (Fintype.card V : ℝ) * (1-p)^4)
    (hleaves : fadingExpectation mass (fun ω =>
      (↑(∑ v, ((adjacentLeaves (graph ω) v).card - 1) : ℕ) : ℝ)) =
      (Fintype.card V : ℝ) * (4*fadingLeafProbability p - 1 + (1-fadingLeafProbability p)^4))
    (hpaths : fadingExpectation mass (fun ω => ((shapeComponents (graph ω) (pathGraph 5)).card : ℝ)) =
      (Fintype.card V : ℝ) * (34*p^4*(1-p)^12 + 16*p^4*(1-p)^11))
    (hcycles : (Fintype.card V : ℝ) * (2*p^6*(1-p)^11) ≤
      fadingExpectation mass (fun ω => ((shapeComponents (graph ω) (cycleGraph 6)).card : ℝ))) :
    fadingExpectation mass (fun ω => (collisionMatchingNumber (graph ω) : ℝ)) /
      (Fintype.card V : ℝ) ≤ fadingUpperBound p := by
  have h := fadingExpectation_collision_defect graph mass hmass hnorm
  rw [hisol, hleaves, hpaths] at h
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  apply (div_le_iff₀ hn).2
  unfold fadingUpperBound
  dsimp only
  nlinarith only [h, hcycles]

theorem fadingStripeBound_half : fadingStripeBound (1/2) = 73/256 := by
  norm_num [fadingStripeBound]

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingExpectation_collision_defect, ``fadingExpectation_le_upperBound,
      ``fadingStripeBound_half] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
