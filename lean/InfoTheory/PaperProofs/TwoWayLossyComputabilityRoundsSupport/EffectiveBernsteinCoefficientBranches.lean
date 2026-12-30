import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinFieldProgram

/-! # Exact coefficient branch values after the row and column have been decoded -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram

open BernsteinFieldBank (dimension persistent output boxView columnView)
open BernsteinFields
open BernsteinRowContinuation (typedMode Mode)

variable {R : Type} [DecidableEq R] [Fintype R]
variable {k l n N J : ℕ}

noncomputable def coefficientResult (e : Bank k l ↪ R) (column : BernsteinLPColumn (dimension k l) n)
    (s : RegisterState R) : BernsteinLPRow k l n N J → RegisterState R
  | .inl _ => boxCoefficientResult (boxView (core e)) s
  | .inr (_, .inl _) => BernsteinFieldBank.simplexCoefficientResult (simplex e) s
  | .inr (_, .inr (.inl _)) => BernsteinCurvatureCoordinates.result
      (BernsteinCurvatureBank.view (curvature e) .left) (BernsteinCurvatureBank.injection .left) column s
  | .inr (_, .inr (.inr _)) => BernsteinCurvatureCoordinates.result
      (BernsteinCurvatureBank.view (curvature e) .right) (BernsteinCurvatureBank.injection .right) column s

def coefficientCost (solver : KhachiyanBinarySolver) (k l n B : ℕ) : Mode → ℕ
  | .box => boxCoefficientTime solver B
  | .plain => BernsteinFieldBank.simplexCoefficientTime solver k l n B
  | .left => BernsteinCurvatureCoordinates.time solver (BernsteinCurvatureBank.injection (k := k) (l := l) .left) n B
  | .right => BernsteinCurvatureCoordinates.time solver (BernsteinCurvatureBank.injection (k := k) (l := l) .right) n B

def coefficientHeight (k l n B : ℕ) : ℕ :=
  max (boxCoefficientWidth B) (max (BernsteinFieldBank.simplexCoefficientWidth k l n B)
    (max (BernsteinCurvatureCoordinates.width (BernsteinCurvatureBank.injection (k := k) (l := l) .left) n B)
      (BernsteinCurvatureCoordinates.width (BernsteinCurvatureBank.injection (k := k) (l := l) .right) n B)))

structure CoefficientInputs (e : Bank k l ↪ R) (s : RegisterState R)
    (c : Fin ((n + 1) ^ dimension k l)) (row : BernsteinLPRow k l n N J) : Prop where
  columns : ∀ i, s.bank (columnDigit (columnView (core e)) i) = ((finFunctionFinEquiv.symm c i).val : ℚ)
  degree : s.bank (persistent (core e) .degree) = (n : ℚ)
  grid : s.bank (persistent (core e) .grid) = (N : ℚ)
  one : s.bank (persistent (core e) .one) = 1
  box : ∀ sign digits, row = .inl (sign, digits) →
    BoxCoefficientLoaded (boxView (core e)) s (finFunctionFinEquiv digits).val c.val sign
  simplex : ∀ m d, row = .inr (m, d) →
    ∀ i, s.bank ((BernsteinFieldBank.rowView (core e)).simplexDigit i) = ((m.val i).val : ℚ)
  curvature : ∀ side (m : BernsteinSimplexNumerators k l N)
    (v : BernsteinDirectionNumerators (side.dimension k l) J),
    row = BernsteinCurvatureBank.row side m v →
    BernsteinCurvatureCoordinates.Inputs (BernsteinCurvatureBank.view (curvature e) side) s (finFunctionFinEquiv.symm c) m v

noncomputable def coefficientBranchInTime (solver : KhachiyanBinarySolver) (e : Bank k l ↪ R)
    (s : RegisterState R) (c : Fin ((n + 1) ^ dimension k l)) (row : BernsteinLPRow k l n N J)
    (hn : 2 ≤ n) (M ε : ℚ) (F : BernsteinSimplexNumerators k l N → ℚ) {B : ℕ} (fit : BankFits B s)
    (loads : CoefficientInputs e s c row) :
    let vals := finFunctionFinEquiv.symm c
    (coefficientBody solver e (typedMode row)).Runs (memory solver s) (memory solver (coefficientResult e vals s row))
      (coefficientCost solver k l n B (typedMode row)) ×
      PLift (BankFits (coefficientHeight k l n B) (coefficientResult e vals s row) ∧
        (coefficientResult e vals s row).bank (output (core e)) =
          (mkRationalBernsteinLP k l n N J hn M ε F).coef row vals) := by
  rcases row with ⟨sign, row⟩ | ⟨m, ⟨⟩ | (v | v)⟩
  · have run := boxCoefficientInTime solver (boxView (core e)) s fit
    have height := boxCoefficient_fits (boxView (core e)) fit
    have coeff := boxCoefficient_value (boxView (core e)) s (finFunctionFinEquiv row) c sign (loads.box sign row rfl)
    refine ⟨run, ⟨height.mono (le_max_left _ _), ?_⟩⟩
    simpa [coefficientResult, mkRationalBernsteinLP] using coeff
  · have run := BernsteinFieldBank.simplexCoefficientInTime solver (simplex e) s m (finFunctionFinEquiv.symm c) fit
      (loads.simplex m (.inl ()) rfl) loads.grid loads.columns loads.degree loads.one
    exact ⟨run.1, ⟨run.2.down.1.mono ((le_max_left _ _).trans (le_max_right _ _)), run.2.down.2⟩⟩
  · have h := loads.curvature .left m v rfl
    have run := BernsteinCurvatureCoordinates.inTime solver _ (BernsteinCurvatureBank.injection .left) h hn fit
    exact ⟨run.run, ⟨run.fits.mono ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      BernsteinCurvatureBank.result_coefficient solver (curvature e) .left h hn M ε F fit⟩⟩
  · have h := loads.curvature .right m v rfl
    have run := BernsteinCurvatureCoordinates.inTime solver _ (BernsteinCurvatureBank.injection .right) h hn fit
    exact ⟨run.run, ⟨run.fits.mono ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      BernsteinCurvatureBank.result_coefficient solver (curvature e) .right h hn M ε F fit⟩⟩

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinFieldProgram
