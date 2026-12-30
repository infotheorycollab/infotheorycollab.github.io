import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBayesLossRegisters
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinTimePolynomial

/-! # Exact polynomial transition and width budgets for the fixed Bayes score and minimum loops -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming

variable {σ : Type}

open MvPolynomial (eval C)

noncomputable def fixedListWidth (n : ℕ) (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ := C (2 ^ n) * (B + 1)

@[simp] theorem fixedListWidth_eval (inputs : σ → ℕ) (n : ℕ) (B : MvPolynomial σ ℕ) :
    eval inputs (fixedListWidth n B) = listHeight n (eval inputs B) := by
  simp [fixedListWidth, listHeight]

private noncomputable def evalCost (inputs : σ → ℕ) (p : MvPolynomial σ ℕ × MvPolynomial σ ℕ) : ℕ × ℕ :=
  (eval inputs p.1, eval inputs p.2)

private noncomputable def collectCost {g a : ℕ} (solver : KhachiyanBinarySolver) (m : ℕ)
    (group : Fin g) : List (Fin a) → MvPolynomial σ ℕ → MvPolynomial σ ℕ × MvPolynomial σ ℕ
  | [], B => (1, B)
  | action :: rest, B =>
    let n := (BayesScoreRegisters.code (m := m) (group, action)).length
    let W := fixedListWidth n B
    let tail := collectCost solver m group rest W
    ((C n * step solver W + 1) + (12 * W + 24) + tail.1, tail.2)

private theorem collectCost_eval {g a : ℕ} (solver : KhachiyanBinarySolver) (m : ℕ) (group : Fin g)
    (inputs : σ → ℕ) (actions : List (Fin a)) (B : MvPolynomial σ ℕ) :
    evalCost inputs (collectCost solver m group actions B) =
      (BayesScoreStore.collectTime solver m group actions (eval inputs B),
        BayesScoreStore.collectWidth m group actions (eval inputs B)) := by
  induction actions generalizing B with
  | nil => simp [collectCost, evalCost, BayesScoreStore.collectTime, BayesScoreStore.collectWidth]
  | cons action rest ih =>
    let n := (BayesScoreRegisters.code (m := m) (group, action)).length
    let W := fixedListWidth n B
    have h := ih W
    have ht := congrArg Prod.fst h
    have hw := congrArg Prod.snd h
    have hW : eval inputs W = listHeight n (eval inputs B) := fixedListWidth_eval inputs n B
    change eval inputs (collectCost solver m group rest W).1 = _ at ht
    change eval inputs (collectCost solver m group rest W).2 = _ at hw
    rw [hW] at ht hw
    simp only [collectCost, evalCost, BayesScoreStore.collectTime, BayesScoreStore.collectWidth,
      BayesScoreStore.time, BayesScoreStore.width, map_add, map_mul, map_one, map_ofNat, MvPolynomial.eval_C,
      step_eval, fixedListWidth_eval]
    exact Prod.ext (by rw [ht]) (by rw [hw])

private noncomputable def sweepCost (solver : KhachiyanBinarySolver) : ℕ → MvPolynomial σ ℕ → MvPolynomial σ ℕ × MvPolynomial σ ℕ
  | 0, B => (1, B)
  | n + 1, B =>
    let W := fixedListWidth 1 B
    let tail := sweepCost solver n W
    ((step solver W + 1) + (12 * W + 27) + tail.1, tail.2)

private theorem sweepCost_eval (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (n : ℕ) (B : MvPolynomial σ ℕ) :
    evalCost inputs (sweepCost solver n B) =
      (RegisterMinimum.sweepTime solver n (eval inputs B), RegisterMinimum.sweepWidth n (eval inputs B)) := by
  induction n generalizing B with
  | zero => simp [sweepCost, evalCost, RegisterMinimum.sweepTime, RegisterMinimum.sweepWidth]
  | succ n ih =>
    have h := ih (fixedListWidth 1 B)
    have ht := congrArg Prod.fst h
    have hw := congrArg Prod.snd h
    simp only [evalCost, fixedListWidth_eval] at ht hw
    simp only [sweepCost, evalCost, RegisterMinimum.sweepTime, RegisterMinimum.sweepWidth,
      RegisterMinimum.time, map_add, map_mul, map_one, map_ofNat, step_eval, fixedListWidth_eval]
    exact Prod.ext (by rw [ht]) (by rw [hw])

private noncomputable def minimumCost {g : ℕ} (solver : KhachiyanBinarySolver) (a m : ℕ) (group : Fin g)
    (B : MvPolynomial σ ℕ) : MvPolynomial σ ℕ × MvPolynomial σ ℕ :=
  let scores := collectCost solver m group (List.finRange a) B
  let sweep := sweepCost solver a scores.2
  (scores.1 + ((12 * scores.2 + 24) + sweep.1), sweep.2)

private theorem minimumCost_eval {g : ℕ} (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (a m : ℕ)
    (group : Fin g) (B : MvPolynomial σ ℕ) :
    evalCost inputs (minimumCost solver a m group B) =
      (BayesMinimum.time solver a m group (eval inputs B), BayesMinimum.width a m group (eval inputs B)) := by
  let scores := collectCost solver m group (List.finRange a) B
  have score := collectCost_eval solver m group inputs (List.finRange a) B
  have ht := congrArg Prod.fst score
  have hw := congrArg Prod.snd score
  change eval inputs scores.2 = _ at hw
  have sweep := sweepCost_eval solver inputs a scores.2
  rw [hw] at sweep
  have st := congrArg Prod.fst sweep
  have sw := congrArg Prod.snd sweep
  simp only [evalCost] at ht st sw
  simp only [minimumCost, evalCost, BayesMinimum.time, BayesMinimum.width, map_add, map_mul, map_ofNat]
  exact Prod.ext (by rw [ht, hw, st]) (by rw [sw])

/-- Group order is fixed by the alphabets; each computation maintains the actual width recurrence. -/
noncomputable def bayesCost {g : ℕ} (solver : KhachiyanBinarySolver) (a m : ℕ) :
    List (Fin g) → MvPolynomial σ ℕ → MvPolynomial σ ℕ × MvPolynomial σ ℕ
  | [], B => (1, B)
  | group :: rest, B =>
    let min := minimumCost solver a m group B
    let W := fixedListWidth 1 (B + min.2)
    let tail := bayesCost solver a m rest W
    (min.1 + (step solver W + 1) + tail.1, tail.2)

theorem bayesCost_eval {g : ℕ} (solver : KhachiyanBinarySolver) (inputs : σ → ℕ) (a m : ℕ)
    (groups : List (Fin g)) (B : MvPolynomial σ ℕ) :
    (eval inputs (bayesCost solver a m groups B).1, eval inputs (bayesCost solver a m groups B).2) =
      BayesLoss.cost solver a m groups (eval inputs B) := by
  induction groups generalizing B with
  | nil => simp [bayesCost, BayesLoss.cost]
  | cons group rest ih =>
    let min := minimumCost solver a m group B
    let W := fixedListWidth 1 (B + min.2)
    have h := minimumCost_eval solver inputs a m group B
    have ht := congrArg Prod.fst h
    have hw := congrArg Prod.snd h
    change eval inputs min.2 = _ at hw
    have hW : eval inputs W = listHeight 1 (eval inputs B + BayesMinimum.width a m group (eval inputs B)) := by
      simp only [W, fixedListWidth_eval, map_add, hw]
    have tail := ih W
    rw [hW] at tail
    have tt := congrArg Prod.fst tail
    have tw := congrArg Prod.snd tail
    change eval inputs min.1 = _ at ht
    let v := listHeight 1 (eval inputs B + BayesMinimum.width a m group (eval inputs B))
    change eval inputs (bayesCost solver a m rest W).1 = (BayesLoss.cost solver a m rest v).1 at tt
    change eval inputs (bayesCost solver a m rest W).2 = (BayesLoss.cost solver a m rest v).2 at tw
    change (eval inputs (min.1 + (step solver W + 1) + (bayesCost solver a m rest W).1),
      eval inputs (bayesCost solver a m rest W).2) =
      (BayesMinimum.time solver a m group (eval inputs B) + (stepBudget solver v + 1) +
        (BayesLoss.cost solver a m rest v).1, (BayesLoss.cost solver a m rest v).2)
    simp only [map_add, map_one, step_eval, ht, hW, tt, tw]
    rfl

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.RationalRegisters.BernsteinTiming
