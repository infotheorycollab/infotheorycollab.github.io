import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalBayesPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinLikelihoodPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalSetupExecution
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTerminalPrecisionPolynomial
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveReducerEntropyPolynomial

/-! # Fixed-alphabet polynomial budgets for terminal preparation and grid right-hand sides -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open MvPolynomial (eval C)

private noncomputable def terminalTotalsCost (solver : KhachiyanBinarySolver) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ × MvPolynomial σ ℕ :=
  let ent := ReducerEntropyLayout.Timing.traversal solver H bits (ReducerEntropyLayout.cutSetQueries k l) B
  let afterEnt := B + ent.2
  let lower := bayesCost solver k k (List.finRange l) afterEnt
  let afterLower := afterEnt + lower.2
  let upper := bayesCost solver l l (List.finRange k) afterLower
  (ent.1 + (lower.1 + upper.1), afterLower + upper.2)

private theorem terminalTotalsCost_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) :
    (eval inputs (terminalTotalsCost solver k l B H bits).1, eval inputs (terminalTotalsCost solver k l B H bits).2) =
      BernsteinTerminal.budgets solver k l (eval inputs B) (eval inputs H) (eval inputs bits) := by
  let qs := ReducerEntropyLayout.cutSetQueries k l
  let ent := ReducerEntropyLayout.Timing.traversal solver H bits qs B
  let afterEnt := B + ent.2
  let lower := bayesCost solver k k (List.finRange l) afterEnt
  let afterLower := afterEnt + lower.2
  let upper := bayesCost solver l l (List.finRange k) afterLower
  have he := ReducerEntropyLayout.Timing.traversal_eval solver inputs H bits qs B
  have hl := bayesCost_eval solver inputs k k (List.finRange l) afterEnt
  have hu := bayesCost_eval solver inputs l l (List.finRange k) afterLower
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  have l₁ := congrArg Prod.fst hl
  have l₂ := congrArg Prod.snd hl
  have u₁ := congrArg Prod.fst hu
  have u₂ := congrArg Prod.snd hu
  change eval inputs ent.1 = _ at e₁
  change eval inputs ent.2 = _ at e₂
  change eval inputs lower.1 = _ at l₁
  change eval inputs lower.2 = _ at l₂
  change eval inputs upper.1 = _ at u₁
  change eval inputs upper.2 = _ at u₂
  have afterEnt_eval : eval inputs afterEnt = eval inputs B +
      (ReducerEntropyLayout.traversalBudget solver (eval inputs H) (eval inputs bits) qs (eval inputs B)).2 := by
    simp only [afterEnt, map_add, e₂]
  have afterLower_eval : eval inputs afterLower = eval inputs afterEnt +
      (BayesLoss.cost solver k k (List.finRange l) (eval inputs afterEnt)).2 := by
    simp only [afterLower, map_add, l₂]
  change (eval inputs (ent.1 + (lower.1 + upper.1)), eval inputs (afterLower + upper.2)) = _
  unfold BernsteinTerminal.budgets
  simp only [map_add, e₁, l₁, u₁, u₂, afterEnt_eval, afterLower_eval]
  rfl

/-- Joint height before the fixed rational finishing instructions. -/
private noncomputable def terminalFinishWidth (solver : KhachiyanBinarySolver) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := B + (terminalTotalsCost solver k l B H bits).2

private theorem terminalFinishWidth_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) : eval inputs (terminalFinishWidth solver k l B H bits) =
      eval inputs B + (BernsteinTerminal.budgets solver k l (eval inputs B) (eval inputs H) (eval inputs bits)).2 := by
  rw [terminalFinishWidth, map_add]
  exact congrArg (eval inputs B + ·) (congrArg Prod.snd (terminalTotalsCost_eval solver inputs k l B H bits))

noncomputable def terminalRhsTime (solver : KhachiyanBinarySolver) (k l : ℕ) (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  (terminalTotalsCost solver k l B H bits).1 +
    (11 * step solver (fixedListWidth 11 (terminalFinishWidth solver k l B H bits)) + 1)

theorem terminalRhsTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) : eval inputs (terminalRhsTime solver k l B H bits) =
      BernsteinTerminal.rhsTime solver k l (eval inputs B) (eval inputs H) (eval inputs bits) := by
  have totals := congrArg Prod.fst (terminalTotalsCost_eval solver inputs k l B H bits)
  change eval inputs (terminalTotalsCost solver k l B H bits).1 = _ at totals
  simp only [terminalRhsTime, BernsteinTerminal.rhsTime, map_add, map_mul, map_one, map_ofNat,
    step_eval, fixedListWidth_eval, terminalFinishWidth_eval, totals]

noncomputable def terminalRhsBank (solver : KhachiyanBinarySolver) (k l : ℕ) (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let base := terminalFinishWidth solver k l B H bits
  base + fixedListWidth 11 base

theorem terminalRhsBank_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (k l : ℕ)
    (B H bits : MvPolynomial σ ℕ) : eval inputs (terminalRhsBank solver k l B H bits) =
      BernsteinTerminal.rhsWidth solver k l (eval inputs B) (eval inputs H) (eval inputs bits) := by
  simp only [terminalRhsBank, BernsteinTerminal.rhsWidth, map_add, fixedListWidth_eval, terminalFinishWidth_eval]

/-- Exact staged clock for coordinate division, likelihoods, entropy, Bayes loss and finishing. -/
noncomputable def terminalGridTime (solver : KhachiyanBinarySolver) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  likelihoodTime solver hk hl B + terminalRhsTime solver k l (likelihoodBank hk hl B) H bits

theorem terminalGridTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (B H bits : MvPolynomial σ ℕ) : eval inputs (terminalGridTime solver hk hl B H bits) =
      BernsteinTerminal.gridRhsTime solver hk hl (eval inputs B) (eval inputs H) (eval inputs bits) := by
  simp only [terminalGridTime, BernsteinTerminal.gridRhsTime, map_add, terminalRhsTime_eval,
    likelihoodTime_eval, likelihoodBank_eval]

noncomputable def terminalGridBank (solver : KhachiyanBinarySolver) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (B H bits : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := terminalRhsBank solver k l (likelihoodBank hk hl B) H bits

theorem terminalGridBank_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) {k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (B H bits : MvPolynomial σ ℕ) : eval inputs (terminalGridBank solver hk hl B H bits) =
      BernsteinTerminal.gridRhsWidth solver hk hl (eval inputs B) (eval inputs H) (eval inputs bits) := by
  simp only [terminalGridBank, BernsteinTerminal.gridRhsWidth, terminalRhsBank_eval, likelihoodBank_eval]

/-- The physical mass-height formula uses the source width and actual grid denominator. -/
noncomputable def terminalMassHeight (k l : ℕ) (Q N : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  C (k + l + 1) * (Q + C (k + l + 2) * (2 * N + 1) + 1) + Q + 8

theorem terminalMassHeight_eval (inputs : σ → ℕ) (k l : ℕ) (Q N : MvPolynomial σ ℕ) :
    eval inputs (terminalMassHeight k l Q N) =
      BernsteinTerminalSetup.massHeight k l (eval inputs Q) (eval inputs N) := by
  simp only [terminalMassHeight, BernsteinTerminalSetup.massHeight, BernsteinTerminalEntropy.massWidth,
    map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_C]

noncomputable def terminalSetupBank {k l : ℕ} {R : Type} (e : BernsteinTerminalSetup.Bank k l ↪ R)
    (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := terminalPrecisionBank (fixedListWidth (BernsteinTerminalSetup.prepareCode e).length B)

theorem terminalSetupBank_eval {k l : ℕ} {R : Type} (inputs : σ → ℕ)
    (e : BernsteinTerminalSetup.Bank k l ↪ R) (B : MvPolynomial σ ℕ) :
    eval inputs (terminalSetupBank e B) = BernsteinTerminalSetup.width e (eval inputs B) := by
  simp only [terminalSetupBank, BernsteinTerminalSetup.width, fixedListWidth_eval, terminalPrecisionBank_eval]

noncomputable def terminalSetupTime (solver : KhachiyanBinarySolver) {k l : ℕ} {R : Type}
    (e : BernsteinTerminalSetup.Bank k l ↪ R) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ :=
  let n := (BernsteinTerminalSetup.prepareCode e).length
  let W := fixedListWidth n B
  (C n * step solver W + 1) + terminalPrecisionTime solver W

theorem terminalSetupTime_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) {k l : ℕ} {R : Type}
    (e : BernsteinTerminalSetup.Bank k l ↪ R) (B : MvPolynomial σ ℕ) :
    eval inputs (terminalSetupTime solver e B) = BernsteinTerminalSetup.time solver e (eval inputs B) := by
  simp only [terminalSetupTime, BernsteinTerminalSetup.time, map_add, map_mul, map_one, MvPolynomial.eval_C,
    step_eval, fixedListWidth_eval, terminalPrecisionTime_eval]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
