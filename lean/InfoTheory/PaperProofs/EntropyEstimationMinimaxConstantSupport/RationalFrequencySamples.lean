import InfoTheory.PaperProofs.EntropyEstimationMinimaxConstantSupport.RationalBandIntegrand

/-! Executable rational frequency nodes and polynomial-cosine samples. -/
open Polynomial
namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

def rationalFrequencyNode (l u : ℚ) (N i : ℕ) : ℚ := l + i*((u-l)/N)

def rationalFrequencySample (p : ℚ[X]) (l u r : ℚ) (N n i : ℕ) : ℚ :=
  let s := rationalFrequencyNode l u N i
  p.eval s * rationalCosTaylor (s*r) n

run_cmd do
  for declaration in #[``rationalFrequencyNode, ``rationalFrequencySample] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
