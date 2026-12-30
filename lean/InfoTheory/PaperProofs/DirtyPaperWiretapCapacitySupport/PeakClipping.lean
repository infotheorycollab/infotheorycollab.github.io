import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.IndependentGaussianCode
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorIMMSE

/-! Measurable peak-power truncation of the resolved waveform. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

/-- A waveform above the allowed block energy is replaced by zero. -/
def peakClip {n : ℕ} (B : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  if blockPower x ≤ B then x else 0

theorem measurable_peakClip {n : ℕ} (B : ℝ) : Measurable (peakClip (n := n) B) := by
  have hp : Measurable (blockPower (n := n)) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2
  exact measurable_id.ite (measurableSet_le hp measurable_const) measurable_const

theorem peakClip_power {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (x : Fin n → ℝ) :
    blockPower (peakClip B x) ≤ B := by
  unfold peakClip
  split
  · assumption
  · simpa [blockPower] using hB

theorem peakClip_eq_of_power {n : ℕ} {B : ℝ} {x : Fin n → ℝ} (h : blockPower x ≤ B) :
    peakClip B x = x := if_pos h

/-- Form the physical Gaussian code by applying the paper's clipping to
a measurable posterior-selected waveform. -/
def clippedWiretapCode {E : Type} [MeasurableSpace E] (σ : Measure E)
    [IsProbabilityMeasure σ] {n m : ℕ} {P Q A B : ℝ} (hP : 0 ≤ P)
    (wave : Fin (m+1) × (Fin n → ℝ) × E → Fin n → ℝ) (hw : Measurable wave)
    (dec : (Fin n → ℝ) → Fin (m+1)) (hd : Measurable dec) :
    GaussianWiretapBlockCode n P Q A B :=
  GaussianWiretapBlockCode.fromIndependentSeed σ hP (peakClip ((n:ℝ)*P) ∘ wave)
    ((measurable_peakClip _).comp hw) dec hd fun x => peakClip_power (by positivity) (wave x)

open Lean in
run_cmd do
  for decl in #[``peakClip, ``measurable_peakClip, ``peakClip_power, ``peakClip_eq_of_power,
      ``clippedWiretapCode] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
