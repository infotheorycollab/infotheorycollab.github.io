import InfoTheory.Core.GaussianOperational
import Mathlib.MeasureTheory.Constructions.Pi

/-! Concatenation of independent analog and digital AWGN noise blocks. -/

noncomputable section

open MeasureTheory ProbabilityTheory InfoTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

/-- Concatenating two independent iid Gaussian blocks produces the
actual iid Gaussian law of their combined block length. -/
theorem awgnNoise_append_preserving (k r : ℕ) (N : ℝ) :
    MeasurePreserving
      (fun z : (Fin k → ℝ) × (Fin r → ℝ) => Fin.append z.1 z.2)
      ((awgnNoise k N).prod (awgnNoise r N)) (awgnNoise (k + r) N) := by
  let ν := gaussianReal 0 N.toNNReal
  let e : Fin k ⊕ Fin r ≃ Fin (k + r) := finSumFinEquiv
  have h₁ := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin k ⊕ Fin r => ℝ) (fun _ => ν)
  have h₂ := measurePreserving_piCongrLeft
    (α := fun _ : Fin (k + r) => ℝ) (fun _ => ν) e
  change MeasurePreserving (fun z : (Fin k → ℝ) × (Fin r → ℝ) => Fin.append z.1 z.2)
    ((Measure.pi fun _ : Fin k => ν).prod (Measure.pi fun _ : Fin r => ν))
    (Measure.pi fun _ : Fin (k + r) => ν)
  convert h₂.comp h₁ using 1
  funext z i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [e, Function.comp_def, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi]
  · intro j
    simp [e, Function.comp_def, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft, MeasurableEquiv.sumPiEquivProdPi]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
