import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStoppedMark
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackObservables
import Mathlib.Probability.Moments.SubGaussian
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackIncrements
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.DSTStackScoreIdentity
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.MarkovWordStreamPrefix
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The stopped mark errors are centered and sub-Gaussian, with the
same exact laws in sufficient finite windows and along independent stacks. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-- The new mark indicator minus its terminal state's transition probability. -/
def dstInsertionMarkError {s : ℕ} (M : PosMarkov s) (j : Fin s) (D : Finset (List (Fin s)))
    (w : ℕ → Fin s) : ℝ :=
  let d := dstInsertDepth D w
  (if w d = j then 1 else 0) - M.P (w (d - 1)) j

private def terminalEvent {s : ℕ} (D : Finset (List (Fin s))) (n : ℕ) (r : Fin s) :
    Set (ℕ → Fin s) := {w | dstInsertDepth D w = n + 1 ∧ w n = r}

private def terminalMarkEvent {s : ℕ} (D : Finset (List (Fin s))) (n : ℕ) (r j : Fin s) :
    Set (ℕ → Fin s) := terminalEvent D n r ∩ {w | w (n + 1) = j}

private theorem measurableSet_terminalMarkEvent {s : ℕ} (i r j : Fin s) (D : Finset (List (Fin s)))
    (n : ℕ) : MeasurableSet (terminalMarkEvent D n r j) := by
  change MeasurableSet (terminalEvent D n r ∩ (fun w : ℕ → Fin s => w (n + 1)) ⁻¹' {j})
  exact (measurableSet_dstInsertion_terminalAt i r D n).inter
    ((measurable_pi_apply (n + 1)) (measurableSet_singleton j))

private theorem dstInsertionMarkError_sum {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (D : Finset (List (Fin s))) (w : ℕ → Fin s) :
    dstInsertionMarkError M j D w = ∑ n ∈ Finset.range (D.sup List.length + 1), ∑ r : Fin s, (
      (terminalMarkEvent D n r j).indicator (fun _ => (1 : ℝ)) w -
        (terminalEvent D n r).indicator (fun _ => M.P r j) w) := by
  classical
  let d := dstInsertDepth D w
  have hPos : 1 ≤ d := (Nat.find_spec
    (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix w k ∉ D) _).1
  have hBound : d ≤ D.sup List.length + 1 := dstInsertDepth_le_dictionary_sup D w
  let n := d - 1
  have hDepth : d = n + 1 := by dsimp only [n]; omega
  have hn : n ∈ Finset.range (D.sup List.length + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single (w n)]
    · by_cases hj : w (n + 1) = j
      · simp [dstInsertionMarkError, show dstInsertDepth D w = n + 1 from hDepth,
          terminalEvent, terminalMarkEvent, hj]
      · simp [dstInsertionMarkError, show dstInsertDepth D w = n + 1 from hDepth,
          terminalEvent, terminalMarkEvent, hj]
    · intro r _ hr
      have hNo : w ∉ terminalEvent D n r := fun h => hr h.2.symm
      simp [terminalMarkEvent, Set.indicator_of_notMem, hNo]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun r _ => ?_
    have hNo : w ∉ terminalEvent D k r := by
      intro h
      have hEq : d = k + 1 := h.1
      exact hk (by omega)
    simp [terminalMarkEvent, Set.indicator_of_notMem, hNo]
  · exact fun h => (h hn).elim

/-- Stopping immediately after the first missing prefix keeps the true
conditional mark probability. In particular the insertion error is centered. -/
theorem dstInsertionMarkError_mean_zero {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) :
    (∫ w, dstInsertionMarkError M j D w ∂markovWordStreamLaw M i) = 0 := by
  let μ := markovWordStreamLaw M i
  let F (n : ℕ) (r : Fin s) (w : ℕ → Fin s) :=
    (terminalMarkEvent D n r j).indicator (fun _ => (1 : ℝ)) w -
      (terminalEvent D n r).indicator (fun _ => M.P r j) w
  have hInt (n : ℕ) (r : Fin s) : Integrable (F n r) μ :=
    ((integrable_const _).indicator (measurableSet_terminalMarkEvent i r j D n)).sub
      ((integrable_const _).indicator (measurableSet_dstInsertion_terminalAt i r D n))
  have hZero (n : ℕ) (r : Fin s) : (∫ w, F n r w ∂μ) = 0 := by
    have hMark : MeasurableSet (terminalMarkEvent D n r j) := measurableSet_terminalMarkEvent i r j D n
    have hTerminal : MeasurableSet (terminalEvent D n r) := measurableSet_dstInsertion_terminalAt i r D n
    dsimp only [F]
    rw [integral_sub ((integrable_const _).indicator hMark) ((integrable_const _).indicator hTerminal),
      integral_indicator_const _ hMark, integral_indicator_const _ hTerminal]
    have h := dstInsertion_stopped_mark_probability_real M i r j D n
    have hEvent : terminalMarkEvent D n r j =
        {w | dstInsertDepth D w = n + 1 ∧ w n = r ∧ w (n + 1) = j} := by
      ext w
      simp [terminalMarkEvent, terminalEvent, and_assoc]
    rw [← hEvent] at h
    change μ.real (terminalMarkEvent D n r j) = M.P r j * μ.real (terminalEvent D n r) at h
    simp only [smul_eq_mul, mul_one]
    rw [h]
    ring
  change (∫ w, dstInsertionMarkError M j D w ∂μ) = 0
  simp_rw [dstInsertionMarkError_sum]
  change (∫ w, ∑ n ∈ Finset.range (D.sup List.length + 1), ∑ r, F n r w ∂μ) = 0
  rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun r _ => hInt n r)]
  simp_rw [integral_finsetSum _ (fun r _ => hInt _ r), hZero, Finset.sum_const_zero]

/-- A fresh Markov word yields a sub-Gaussian mark error, uniformly over
the deterministic dictionary already built by the previous words. -/
theorem dstInsertionMarkError_subgaussian {s : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) :
    HasSubgaussianMGF (dstInsertionMarkError M j D) 1 (markovWordStreamLaw M i) := by
  classical
  have hMeas : Measurable (dstInsertionMarkError M j D) := by
    rw [funext (dstInsertionMarkError_sum M j D)]
    exact Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun r _ =>
      (measurable_const.indicator (measurableSet_terminalMarkEvent i r j D n)).sub
        (measurable_const.indicator (measurableSet_dstInsertion_terminalAt i r D n))
  have hBound (w : ℕ → Fin s) : dstInsertionMarkError M j D w ∈ Set.Icc (-1 : ℝ) 1 := by
    have hP0 := (M.pos (w (dstInsertDepth D w - 1)) j).le
    have hP1 := (M.P_lt_one (w (dstInsertDepth D w - 1)) j).le
    simp only [dstInsertionMarkError, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith
  have hCoeff : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2) = 1 := by
    rw [show (1 : ℝ) - (-1) = 2 by norm_num, Real.nnNorm_two]
    norm_num
  simpa only [hCoeff] using (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hMeas.aemeasurable
    (ae_of_all (markovWordStreamLaw M i) hBound) (dstInsertionMarkError_mean_zero M i j D))

/-- A score accumulated as independent observations update a running state. -/
def accumulatedStackScore {α σ : Type*} (step : σ → α → σ) (score : σ → α → ℝ) :
    σ → List α → ℝ
  | _, [] => 0
  | d, w :: ws => score d w + accumulatedStackScore step score (step d w) ws

/-- A uniform one-step bound applies at the random current state, and
successive factors multiply exactly under the stack's independent law. -/
theorem weightedListMean_accumulated_exp_le {α σ : Type*} [Fintype α] (P : α → ℝ)
    (hP : ∀ a, 0 ≤ P a) (step : σ → α → σ) (score : σ → α → ℝ)
    (t K : ℝ) (hK : 0 ≤ K) (hOne : ∀ d, (∑ a, P a * Real.exp (t * score d a)) ≤ K)
    (n : ℕ) (d : σ) :
    weightedListMean P n (fun ws => Real.exp (t * accumulatedStackScore step score d ws)) ≤ K ^ n := by
  induction n generalizing d with
  | zero => simp [weightedListMean, accumulatedStackScore]
  | succ n ih =>
    simp only [weightedListMean, accumulatedStackScore, mul_add, Real.exp_add]
    calc
      _ = ∑ a, (P a * Real.exp (t * score d a)) *
          weightedListMean P n (fun ws => Real.exp (t * accumulatedStackScore step score (step d a) ws)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        have hMul : ∀ m : ℕ, ∀ (F : List α → ℝ) (c : ℝ),
            weightedListMean P m (fun xs => c * F xs) = c * weightedListMean P m F := by
          intro m
          induction m with
          | zero => intros; rfl
          | succ m ih' =>
            intro F c
            simp only [weightedListMean, ih', Finset.mul_sum, mul_left_comm c]
        rw [hMul, mul_assoc]
      _ ≤ ∑ a, (P a * Real.exp (t * score d a)) * K ^ n :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ih (step d a))
          (mul_nonneg (hP a) (Real.exp_pos _).le)
      _ ≤ K ^ (n + 1) := by
        rw [← Finset.sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (hOne d) (pow_nonneg hK n)

/-- A centered one-step score remains centered when accumulated along
the independent stack, although its state can depend on earlier words. -/
theorem weightedListMean_accumulated_mean_zero {α σ : Type*} [Fintype α] (P : α → ℝ)
    (hMass : ∑ a, P a = 1) (step : σ → α → σ) (score : σ → α → ℝ)
    (hOne : ∀ d, (∑ a, P a * score d a) = 0) (n : ℕ) (d : σ) :
    weightedListMean P n (accumulatedStackScore step score d) = 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    simp only [weightedListMean, accumulatedStackScore, weightedListMean_add,
      weightedListMean_const P hMass, ih, add_zero]
    exact hOne d

private theorem dstInsertionMarkError_window {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (hD : D.sup List.length < n) (v : ℕ → Fin s) :
    dstInsertionMarkError M j D (padStackWord i (fun k : Fin (n + 1) => v k.val)) =
      dstInsertionMarkError M j D v := by
  let w := padStackWord i (fun k : Fin (n + 1) => v k.val)
  have hWin (k : ℕ) (hk : k < n + 1) : w k = v k := by simp [w, padStackWord, hk]
  have hObs := dstInsertion_observed_within D w v (N := n + 1) (by omega) hWin
  have hDepth := dstInsertDepth_le_dictionary_sup D v
  change dstInsertionMarkError M j D w = _
  rw [dstInsertionMarkError, dstInsertionMarkError, hObs.1]
  have hMark : w (dstInsertDepth D v) = v (dstInsertDepth D v) := hWin _ (by omega)
  have hTerminal : w (dstInsertDepth D v - 1) = v (dstInsertDepth D v - 1) := hWin _ (by omega)
  rw [hMark, hTerminal]

private theorem dstInsertionMarkError_weightedSum {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (hD : D.sup List.length < n) (F : ℝ → ℝ) :
    (∑ w, (markovWordPMF M n i w).toReal * F (dstInsertionMarkError M j D (padStackWord i w))) =
      ∫ v, F (dstInsertionMarkError M j D v) ∂markovWordStreamLaw M i := by
  let project (v : ℕ → Fin s) (k : Fin (n + 1)) := v k.val
  let f (w : Fin (n + 1) → Fin s) := F (dstInsertionMarkError M j D (padStackWord i w))
  have hProject : Measurable project := Measurable.of_eval fun k => measurable_pi_apply k.val
  have hf : Measurable f := Measurable.of_discrete
  have hPi : (markovWordStreamLaw M i).map project = (markovWordPMF M n i).toMeasure :=
    markovWordStream_prefix_map M i n
  change (∑ w, (markovWordPMF M n i w).toReal • f w) = _
  rw [← PMF.integral_eq_sum, ← hPi, integral_map hProject.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun v => congrArg F (dstInsertionMarkError_window M i j D hD v))

/-- The true last-mark error has zero expectation under a sufficient
finite window of its source word. -/
theorem dstInsertionMarkError_finite_mean {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (hD : D.sup List.length < n) :
    (∑ w, (markovWordPMF M n i w).toReal * dstInsertionMarkError M j D (padStackWord i w)) = 0 := by
  exact (dstInsertionMarkError_weightedSum M i j D hD id).trans (dstInsertionMarkError_mean_zero M i j D)

/-- The uniform one-step mark bound is the same for finite word
windows and for the infinite Markov tape. -/
theorem dstInsertionMarkError_finite_exp_le {s n : ℕ} (M : PosMarkov s) (i j : Fin s)
    (D : Finset (List (Fin s))) (hD : D.sup List.length < n) (t : ℝ) :
    (∑ w, (markovWordPMF M n i w).toReal *
      Real.exp (t * dstInsertionMarkError M j D (padStackWord i w))) ≤ Real.exp (t ^ 2 / 2) := by
  rw [dstInsertionMarkError_weightedSum M i j D hD (fun x => Real.exp (t * x))]
  have h := (dstInsertionMarkError_subgaussian M i j D).mgf_le t
  simpa only [mgf, NNReal.coe_one, one_mul] using h

private theorem sum_terminal_row_at_stack {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (D : Finset (List (Fin s))) (xs : List (ℕ → Fin s)) :
    accumulatedStackScore dstInsert (dstInsertionMarkError M j) D xs =
      ((dstStackObservations D xs).map (fun p => if p.2 = j then (1 : ℝ) else 0)).sum -
        ((dstInsertedNodes D xs).map (fun w => (w.getLast?).elim 0 (fun r => M.P r j))).sum := by
  induction xs generalizing D with
  | nil => simp [accumulatedStackScore, dstInsertedNodes, dstStackObservations]
  | cons x xs ih =>
    let d := dstInsertDepth D x
    have hd : 1 ≤ d := (Nat.find_spec (p := fun k : ℕ => 1 ≤ k ∧ stringPrefix x k ∉ D) _).1
    have hLast : (stringPrefix x (dstInsertDepth D x)).getLast? = some (x (dstInsertDepth D x - 1)) := by
      change (stringPrefix x d).getLast? = some (x (d - 1))
      have hEq : d = d - 1 + 1 := by omega
      conv_lhs => rw [hEq, stringPrefix, List.ofFn_succ_last]
      simp
    simp only [accumulatedStackScore, dstInsertionMarkError, dstInsertedNodes, dstStackObservations,
      List.map_cons, List.sum_cons, ih, hLast, Option.elim]
    ring

/-- Summed mark errors are exactly observed marks minus the transition
row sum over the stored dictionary nodes. -/
theorem dstStackMarkError_eq_observed_sub_nodeStat {s : ℕ} (M : PosMarkov s) (j : Fin s)
    (xs : List (ℕ → Fin s)) :
    accumulatedStackScore dstInsert (dstInsertionMarkError M j) ∅ xs =
      stackScore (fun _ l => if l = j then 1 else 0) xs -
        ∑ w ∈ dstStackFold ∅ xs, (w.getLast?).elim 0 (fun r => M.P r j) := by
  rw [sum_terminal_row_at_stack, dstStackFold_sum_score]
  simp [stackScore]

end InfoTheory.PaperProofs.MarkovLz78Oscillations
