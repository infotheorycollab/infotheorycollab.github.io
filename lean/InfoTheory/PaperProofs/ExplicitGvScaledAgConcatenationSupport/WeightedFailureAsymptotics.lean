import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WeightedFailure
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.GenusWeightedTail
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.FailureExponent
import Lean.Util.CollectAxioms

/-! From uniform tilted-moment domination to an exponential tower failure bound. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Uniform per-word moment control gives the same exponential failure bound
for any nonnegative multiplier law with the requisite scalar margins. -/
theorem agTower_weightedFailure_exponent {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tower : AbstractAGTower F) (m : ℕ) (Ω : ℕ → Type*) [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (W : ∀ i, Ω i → (Fin (tower.n i) → F) → ℕ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hW : ∀ i a f, W i a f ≤ tower.n i * m)
    {u δ z β ε : ℝ} (hu : 0 < u) (hu1 : u < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (hLow : ∀ i (f : Fin (tower.n i) → F), f ≠ 0 → (∑ a : Ω i, μ i a * z ^ W i a f) ≤ β ^ hammingWt f)
    (hHigh : ∀ i (f : Fin (tower.n i) → F), f ≠ 0 →
      (∑ a : Ω i, μ i a * z ^ (tower.n i * m - W i a f)) ≤ β ^ hammingWt f) :
    let Q := Fintype.card F
    let γ := (Real.sqrt (Q : ℝ) - 1)⁻¹
    let q := q0Param Q β
    γ < u →
    (Q : ℝ) ^ γ * (Real.exp 1 * q / (u - γ)) ^ (u - γ) < 1 →
    -(δ * (m : ℝ)) * Real.log z + u * Real.log (Q : ℝ) + Real.log (Ztilde Q β) <
      -(ε * (m : ℝ)) * Real.log 2 →
    ∀ᶠ i in atTop, ∀ C : AbstractAGCode F (tower.n i) ⌊u * (tower.n i : ℝ)⌋₊ (tower.g i),
      outerFailureMass (m := m) C (μ i) (W i) δ ≤ (2 : ℝ) ^ (-(ε * ((tower.n i : ℝ) * (m : ℝ)))) := by
  intro Q γ q hgap hContract hMargin
  let P := fun i => 2 * (1 + (Q : ℝ) ^ tower.g i * binTailGt (tower.n i) q
    (⌊u * (tower.n i : ℝ)⌋₊ - tower.g i))
  have hQ : 2 ≤ Q := Fintype.one_lt_card
  have hTail := agTower_genusWeighted_tail_tendsto tower hu.le hu1 hgap
    (q0Param_pos hQ hβ0 hβ1) (q0Param_lt_one hQ hβ0 hβ1) hContract
  have hP : Tendsto P atTop (𝓝 2) := by
    simpa only [add_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).add hTail).const_mul (2 : ℝ)
  have hPlo := (tendsto_order.1 hP).1 1 (by norm_num)
  have hPhi := (tendsto_order.1 hP).2 3 (by norm_num)
  have hPsize : ∀ᶠ i in atTop, 1 ≤ P i ∧ P i ≤ 3 * (tower.n i : ℝ) := by
    filter_upwards [hPlo, hPhi, tower.n_tendsto.eventually_ge_atTop 1] with i hlo hhi hni
    constructor <;> linarith only [hlo, hhi, hni]
  have hPpos : ∀ᶠ i in atTop, 0 < P i := hPlo.mono fun _ h => zero_lt_one.trans h
  have hlogP := log_prefactor_div_tendsto tower.n_tendsto (by norm_num : (0 : ℝ) < 3) hPsize
  have hExp := agTower_eventually_failure_exponent tower hu.le m hz0 (Ztilde_pos hQ hβ0 hβ1) hPpos hlogP hMargin
  filter_upwards [hExp] with i hi
  intro C
  refine (outerFailureMass_le_of_tiltedMoments C (μ i) (W i) (hμ i) (hW i) hz0 hz1 hβ0 hβ1
    (fun f _ hf => hLow i f hf) (fun f _ hf => hHigh i f hf)).trans ?_
  convert hi using 1 <;> dsimp only [P, q, Q] <;> ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  let axioms ← collectAxioms ``agTower_weightedFailure_exponent
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for agTower_weightedFailure_exponent: {axioms}"
