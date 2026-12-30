import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookPackingAverage
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalPackingBound

/-! The ideal decoder error averaged over the full Gaussian book. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Receiver packing averaged over an independent transmitted row, with
the same finite false-alarm factor and exponential true-row bound. -/
theorem gaussianPacking_average {u w v d τ : ℝ} (hu : 0 < u) (hw : 0 < w)
    (hv : 0 < v) (hvar : w = v+d^2*u) (hτ : τ < log w/2-log v/2) :
    ∃ γ > 0, ∀ (n m l : ℕ) (ν : Measure (Fin m × Fin l)) [IsProbabilityMeasure ν],
      let U := Fin n → ℝ
      let μ := books (normalSD (sqrt u)) n
      let f := blockLog (n := n) (gaussianIota (sqrt u) (sqrt w) (d*sqrt u/sqrt w) (sqrt v/sqrt w))
      let K := gaussianAffineRows (n := n) d v.toNNReal
      let W := Measure.pi (fun _ : Fin m × Fin l => μ)
      ((ν.prod W) ⊗ₘ K.comap (fun p : (Fin m × Fin l) × (Fin m × Fin l → U) => p.2 p.1)
        measurable_selectedWord).real {p | packingDecoder f (n*τ) (p.2,p.1.2) ≠ some p.1.1.1}
        ≤ exp (-(n:ℝ)*γ) + (m:ℝ)*l*exp (-(n*τ)) := by
  obtain ⟨γ,hγ,h⟩ := gaussian_receiver_packing hu hw hv hvar hτ
  refine ⟨γ,hγ,?_⟩
  intro n m l ν _ U μ f K W
  have hf : Measurable f := by unfold f blockLog gaussianIota; fun_prop
  have hAvg := bookPacking_average ν μ K f hf (n*τ)
    (ENNReal.ofReal (exp (-(n:ℝ)*γ)) + (m:ℝ≥0∞)*l*ENNReal.ofReal (exp (-(n*τ))))
    (h n m l)
  have hβ : ENNReal.ofReal (exp (-(n:ℝ)*γ) + (m:ℝ)*l*exp (-(n*τ))) =
      ENNReal.ofReal (exp (-(n:ℝ)*γ)) + (m:ℝ≥0∞)*l*ENNReal.ofReal (exp (-(n*τ))) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp
  rw [← hβ] at hAvg
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hAvg

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``gaussianPacking_average
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussianPacking_average depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
