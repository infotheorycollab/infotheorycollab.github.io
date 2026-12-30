import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinAffineHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinTapeOperandHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveSourceSlopeLP
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveRateProgramBounds

/-! # Natural prefix width words from the measured source and dual-grid scale -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix

/-- A fixed margin also covers the constant 4 used by the actual setup. -/
def sourceWidthCoefficients (k l slack : ℕ) : BernsteinAffineHeight.Coefficients :=
  ⟨4, 0, k * l + 6 + slack⟩

def sourceWidth (k l slack length : ℕ) : ℕ :=
  (sourceWidthCoefficients k l slack).eval length 0

theorem sourceWidth_formula (k l slack length : ℕ) : sourceWidth k l slack length = k * l + 4 * length + 6 + slack := by
  simp [sourceWidth, sourceWidthCoefficients, BernsteinAffineHeight.Coefficients.eval]
  omega

theorem sourceSlope_fits_width (I : RationalTwoWayInput) (hk : 0 < I.k) (hl : 0 < I.l) (slack : ℕ) :
    BernsteinRatHeight (SourceSlopeLP.slope I hk hl) (sourceWidth I.k I.l slack I.binaryEncoding.length) := by
  obtain ⟨_, hd₁, hd₂, hlam₁, hlam₂, _⟩ := I.binaryInput_heights
  have slope := rationalBernsteinSourceSlope_height hk hl I.d₁ hd₁ I.d₂ hd₂ I.D hlam₁ hlam₂
  exact slope.mono (by rw [sourceWidth_formula]; omega)

def dualWidthCoefficients (k l slack : ℕ) : BernsteinAffineHeight.Coefficients :=
  ⟨26, 2, 26 * (k * l + 1) + 82 + slack⟩

def dualSourceWidth (k l slack length scale : ℕ) : ℕ :=
  (dualWidthCoefficients k l slack).eval length scale

theorem dualSourceWidth_eq (I : RationalTwoWayInput) (slack scale : ℕ) :
    dualSourceWidth I.k I.l slack I.binaryEncoding.length scale = I.gridOperandHeight scale + slack := by
  simp [dualSourceWidth, dualWidthCoefficients, BernsteinAffineHeight.Coefficients.eval,
    RationalTwoWayInput.gridOperandHeight]
  ring

variable {R : Type} [DecidableEq R] [Fintype R]

def sourceWidthInTime (solver : KhachiyanBinarySolver) (a : BernsteinAffineHeight.Field ↪ R)
    (k l slack : ℕ) (s : RegisterState R) {B : ℕ} (fit : BankFits B s) :
    let c := sourceWidthCoefficients k l slack
    (BernsteinAffineHeight.routine solver a c).Runs (memory solver s)
      (memory solver (BernsteinAffineHeight.result a c s)) (BernsteinAffineHeight.budget solver c B) :=
  BernsteinAffineHeight.inTime solver a _ s fit

omit [Fintype R] in
theorem sourceWidth_exact {a : BernsteinAffineHeight.Field ↪ R} {s : RegisterState R} {length ignored : ℕ}
    (h : BernsteinAffineHeight.Loaded a s length ignored) (k l slack : ℕ) :
    (BernsteinAffineHeight.result a (sourceWidthCoefficients k l slack) s).bank (a .output) =
      (sourceWidth k l slack length : ℚ) := by
  rw [(BernsteinAffineHeight.result_exact h _).height]
  simp [sourceWidth, sourceWidthCoefficients, BernsteinAffineHeight.Coefficients.eval]

omit [Fintype R] in
theorem sourceWidth_fit {a : BernsteinAffineHeight.Field ↪ R} {s : RegisterState R} {length ignored B : ℕ}
    (h : BernsteinAffineHeight.Loaded a s length ignored) (k l slack : ℕ) (fit : BankFits B s)
    (hB : B ≤ sourceWidth k l slack length) :
    BankFits (sourceWidth k l slack length) (BernsteinAffineHeight.result a (sourceWidthCoefficients k l slack) s) := by
  let c := sourceWidthCoefficients k l slack
  have eq : c.eval length ignored = sourceWidth k l slack length := by
    simp [c, sourceWidth, sourceWidthCoefficients, BernsteinAffineHeight.Coefficients.eval]
  rw [← eq] at hB ⊢
  apply BernsteinAffineHeight.result_fits_declared h c fit hB
  · rw [eq, sourceWidth_formula]; simp [c, sourceWidthCoefficients]; omega
  · simp [c, sourceWidthCoefficients]

def dualSourceWidthInTime (solver : KhachiyanBinarySolver) (a : BernsteinAffineHeight.Field ↪ R)
    (k l slack : ℕ) (s : RegisterState R) {B : ℕ} (fit : BankFits B s) :
    let c := dualWidthCoefficients k l slack
    (BernsteinAffineHeight.routine solver a c).Runs (memory solver s)
      (memory solver (BernsteinAffineHeight.result a c s)) (BernsteinAffineHeight.budget solver c B) :=
  BernsteinAffineHeight.inTime solver a _ s fit

omit [Fintype R] in
theorem dualSourceWidth_exact {a : BernsteinAffineHeight.Field ↪ R} {s : RegisterState R} {length scale : ℕ}
    (h : BernsteinAffineHeight.Loaded a s length scale) (k l slack : ℕ) :
    (BernsteinAffineHeight.result a (dualWidthCoefficients k l slack) s).bank (a .output) =
      (dualSourceWidth k l slack length scale : ℚ) :=
  (BernsteinAffineHeight.result_exact h _).height

omit [Fintype R] in
theorem dualSourceWidth_fit {a : BernsteinAffineHeight.Field ↪ R} {s : RegisterState R} {length scale B : ℕ}
    (h : BernsteinAffineHeight.Loaded a s length scale) (k l slack : ℕ) (fit : BankFits B s)
    (hB : B ≤ dualSourceWidth k l slack length scale) :
    BankFits (dualSourceWidth k l slack length scale) (BernsteinAffineHeight.result a (dualWidthCoefficients k l slack) s) := by
  apply BernsteinAffineHeight.result_fits_declared h _ fit hB
  all_goals
    simp [dualWidthCoefficients, BernsteinAffineHeight.Coefficients.eval]
    omega

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldBank.Prefix
