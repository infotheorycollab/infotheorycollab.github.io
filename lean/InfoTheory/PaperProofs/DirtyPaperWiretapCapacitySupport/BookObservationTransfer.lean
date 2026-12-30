import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.NormalizedBookOutput
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.WiretapTVError

/-! Agreement of the clipped and ideal Gaussian experiments below the energy cap. -/

open MeasureTheory ProbabilityTheory Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Pack (M J : Type) (n : ℕ) := ((M × V n) × J) × (V n × V n)

variable {M J : Type} [Fintype M] [Fintype J] [MeasurableSpace M] [MeasurableSpace J]
  [MeasurableSingletonClass M] [MeasurableSingletonClass J] {n : ℕ}

/-- The transmit waveform before peak-power truncation. -/
def rawBookInput {M J : Type} {n : ℕ} (Q ℓ : ℝ) (w : M × J → V n) (p : Pack M J n) : V n :=
  w (p.1.1.1,p.1.2) + (ℓ-Real.sqrt Q) • p.1.1.2

/-- The two normalized Gaussian receiver observations of the unclipped input. -/
def idealBookObservations {M J : Type} {n : ℕ} (ℓ A B : ℝ)
    (w : M × J → V n) (p : Pack M J n) : M × V n × V n :=
  let u := w (p.1.1.1,p.1.2) + ℓ • p.1.1.2
  (p.1.1.1,(Real.sqrt A)⁻¹ • u+p.2.1,(Real.sqrt B)⁻¹ • u+p.2.2)

theorem rawBookInput_measurable (Q ℓ : ℝ) (w : M × J → V n) :
    Measurable (rawBookInput Q ℓ w) := by
  have hw : Measurable (fun p : Pack M J n => w (p.1.1.1,p.1.2)) :=
    (measurable_of_countable w).comp (by fun_prop)
  exact hw.add ((show Measurable (fun p : Pack M J n => p.1.1.2) by fun_prop).const_smul (ℓ-Real.sqrt Q))

theorem idealBookObservations_measurable (ℓ A B : ℝ) (w : M × J → V n) :
    Measurable (idealBookObservations ℓ A B w) := by
  have hu : Measurable (fun p : Pack M J n => w (p.1.1.1,p.1.2) + ℓ • p.1.1.2) := by
    have hw : Measurable (fun p : Pack M J n => w (p.1.1.1,p.1.2)) :=
      (measurable_of_countable w).comp (by fun_prop)
    exact hw.add ((show Measurable (fun p : Pack M J n => p.1.1.2) by fun_prop).const_smul ℓ)
  exact (show Measurable (fun p : Pack M J n => p.1.1.1) by fun_prop).prodMk
    (((hu.const_smul (Real.sqrt A)⁻¹).add (by fun_prop)).prodMk
      ((hu.const_smul (Real.sqrt B)⁻¹).add (by fun_prop)))

theorem clippedBookObservations_eq {M J : Type} {n : ℕ} (P Q ℓ A B : ℝ)
    (w : M × J → V n) (p : Pack M J n) (h : blockPower (rawBookInput Q ℓ w p) ≤ (n:ℝ)*P) :
    clippedBookObservations P Q ℓ A B w p = idealBookObservations ℓ A B w p := by
  let g := p.1.1.2
  let a := w (p.1.1.1,p.1.2)
  have he : rawBookInput Q ℓ w p + Real.sqrt Q • g = a + ℓ • g := by
    change (a+(ℓ-Real.sqrt Q) • g) + Real.sqrt Q • g = a+ℓ • g
    rw [add_assoc, ← add_smul, sub_add_cancel]
  unfold clippedBookObservations idealBookObservations
  change (p.1.1.1,
    (Real.sqrt A)⁻¹ • (peakClip ((n:ℝ)*P) (rawBookInput Q ℓ w p)+Real.sqrt Q • g)+p.2.1,
    (Real.sqrt B)⁻¹ • (peakClip ((n:ℝ)*P) (rawBookInput Q ℓ w p)+Real.sqrt Q • g)+p.2.2) = _
  rw [peakClip_eq_of_power h, he]

open Lean in
run_cmd do
  for decl in #[``rawBookInput, ``idealBookObservations, ``rawBookInput_measurable,
      ``idealBookObservations_measurable, ``clippedBookObservations_eq] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
