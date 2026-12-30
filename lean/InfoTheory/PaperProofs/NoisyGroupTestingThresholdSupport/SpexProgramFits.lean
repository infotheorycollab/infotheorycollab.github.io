import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexLiteralBound
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexInitProgram
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexCardinality

/-! Uniform literal bounds for the three stages of the decoder. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
variable {M n T k : ℕ}

theorem others_fit (hm : 1 ≤ M) (i : Fin n) (j : Fin T) : (others i j).Fits M := by
  simp only [others,Expr.Fits]
  intro l
  by_cases h : l = i <;> simp [h,hm]

theorem init_fits (hm : 1 ≤ M) {u : Fin n → Fin T → Bool → ℤ} {z : ℤ}
    (hu : ∀ i j y, (u i j y).natAbs ≤ M) (hz : z.natAbs ≤ M)
    (g : Fin n → ℕ) (t : ℕ) (i : Fin n) : (initBit u z g t i).Fits M := by
  by_cases h : g i = t <;> simp [initBit,weightedRow,Expr.Fits,others_fit hm,hu,hz,h,hm]

theorem round_fits (hm : 1 ≤ M) {D : ℕ} {c : ℚ}
    (hc : c.num.natAbs*D ≤ M) (hd : c.den ≤ M)
    (i : Fin n) : (roundBit T D c i).Fits M := by
  simp [roundBit,rowValue,Expr.Fits,others_fit hm,Int.natAbs_mul,hc,hd]

theorem repair_fits (hm : 1 ≤ M) (hn : n ≤ M)
    (hk : k ≤ n) (i : Fin n) : (repairBit T hk i).Fits M := by
  by_cases h : i ∈ fallback hk <;>
    simp [repairBit,sizeExpr,Expr.Fits,h,hk.trans hn,hm]

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex in
run_cmd do
  for result in [``init_fits,``round_fits,``repair_fits] do
    let axs ← collectAxioms result
    let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
    unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
