import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianStateBlock
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IdealSelectedWord
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianPeakPower

/-! Input law in the ideal Gaussian random book experiment. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Averaging over the iid book and its independently selected index gives
the actual Gaussian block input before peak-power truncation. -/
theorem ideal_gaussian_input (ν : Measure J) [IsProbabilityMeasure ν]
    (n : ℕ) {P Q : ℝ} {p : ℝ × ℝ} (hQ : 0 ≤ Q) (hp : p ∈ feasible P Q)
    (hr : 0 < residual p) (ℓ : ℝ) :
    let u := residual p + (p.2-ℓ)^2
    let d := (p.2-ℓ) / u
    let v := (residual p/u).toNNReal
    let μ := Measure.pi fun _ : Fin n => gaussianReal 0 u.toNNReal
    let K := gaussianAffineRows (n := n) d v
    let Draw := (ν.prod (Measure.pi fun _ : J => μ)) ⊗ₘ K.comap _ measurable_selectedWord
    Draw.map (fun z i => z.1.2 z.1.1 i + (ℓ - Real.sqrt Q) * z.2 i) =
      heatNoise n (p.1 + Q - 2 * p.2 * Real.sqrt Q) := by
  intro u d v μ K Draw
  let A := Fin n → ℝ
  let obs := fun z : (J × (J → A)) × A => (z.1.2 z.1.1, z.2)
  let signal := fun z : A × A => fun i => z.1 i + (ℓ - Real.sqrt Q) * z.2 i
  have hm : Measurable obs := (measurable_selectedWord.comp measurable_fst).prodMk measurable_snd
  have hs : Measurable signal := by unfold signal; fun_prop
  change Draw.map (signal ∘ obs) = _
  rw [← Measure.map_map hs hm, show Draw.map obs = μ ⊗ₘ K from
    ideal_selectedWord_observation ν μ K, ← auxiliary_state_block n hr p.2 ℓ]
  have ha : Measurable (U p.2 (residual p) ℓ) := by unfold U T G; fun_prop
  have hg : Measurable G := by unfold G; fun_prop
  have hrows : Measurable (fun z : Fin n → Space =>
      ((fun i => U p.2 (residual p) ℓ (z i)), fun i => G (z i))) :=
    (Measurable.of_eval fun i => ha.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i => hg.comp (measurable_pi_apply i))
  rw [Measure.map_map hs hrows]
  have he : signal ∘ (fun z : Fin n → Space =>
      ((fun i => U p.2 (residual p) ℓ (z i)), fun i => G (z i))) =
      fun z i => input Q p.2 (residual p) (z i) := by
    funext z i
    exact (input_affine_aux Q p.2 (residual p) ℓ (z i)).symm
  rw [he]
  exact input_block_gaussian n hQ hp

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``ideal_gaussian_input
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "ideal_gaussian_input depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
