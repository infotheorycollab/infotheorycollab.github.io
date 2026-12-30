import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBudgets
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveBernsteinWork

/-! # Counted scans of the rational input tables and relaxation parameters -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
namespace ArithmeticWork

private def comparisonFold (f : ℚ → ℚ → ℚ) (seed : ℚ) : List ℚ → ArithmeticWork ℚ
  | [] => exact seed
  | q :: qs => unary id (comparisonFold f (f seed q) qs)

private theorem comparisonFold_result (f : ℚ → ℚ → ℚ) (seed : ℚ) (l : List ℚ) :
    (comparisonFold f seed l).result = l.foldl f seed := by
  induction l generalizing seed with
  | nil => rfl
  | cons q l ih => exact ih _

private theorem comparisonFold_steps (f : ℚ → ℚ → ℚ) (seed : ℚ) (l : List ℚ) :
    (comparisonFold f seed l).steps = l.length := by
  induction l generalizing seed with
  | nil => rfl
  | cons q l ih => simp [comparisonFold, unary, ih]

/-- Scan for a positive minimum, using one test per entry and a minimum comparison
per remaining entry after the first. -/
def leastPositive (entries : List ℚ) : ArithmeticWork ℚ :=
  match entries.filter fun q => decide (0 < q) with
  | [] => ⟨1, entries.length⟩
  | q :: qs =>
      let out := comparisonFold min q qs
      ⟨out.result, entries.length + out.steps⟩

@[simp] theorem leastPositive_result (entries : List ℚ) :
    (leastPositive entries).result = leastPositiveOrOne entries := by
  cases h : entries.filter (fun q => decide (0 < q)) with
  | nil => simp [leastPositive, leastPositiveOrOne, h]
  | cons q qs =>
    simp only [leastPositive, leastPositiveOrOne, h, comparisonFold_result, List.min?_cons', Option.getD_some]

theorem leastPositive_steps (entries : List ℚ) :
    (leastPositive entries).steps ≤ 2 * entries.length := by
  unfold leastPositive
  split
  · change entries.length ≤ 2 * entries.length
    omega
  · next q qs h =>
    have hle := List.length_filter_le (p := fun q : ℚ => decide (0 < q)) entries
    rw [h, List.length_cons] at hle
    simp only [comparisonFold_steps]
    omega

/-- The maximum distortion scan starts at zero, as in the executable estimator. -/
def scanDmax (I : RationalTwoWayInput) : ArithmeticWork ℚ :=
  comparisonFold max 0 (rationalTableEntries I.d₁ ++ rationalTableEntries I.d₂)

@[simp] theorem scanDmax_result (I : RationalTwoWayInput) : (scanDmax I).result = I.Dmax := by
  simp only [scanDmax, RationalTwoWayInput.Dmax, comparisonFold_result, List.cons_append, List.max?_cons', Option.getD_some]

private theorem tableEntries_length {k l : ℕ} (p : Fin k → Fin l → ℚ) :
    (rationalTableEntries p).length = k * l := by
  rw [rationalTableEntries, List.length_flatten, List.map_ofFn]
  change (List.ofFn (fun i : Fin k => (List.ofFn (p i)).length)).sum = _
  simp [List.ofFn_const, List.sum_replicate]

theorem scanDmax_steps (I : RationalTwoWayInput) :
    (scanDmax I).steps = I.k ^ 2 + I.l ^ 2 := by
  simp [scanDmax, comparisonFold_steps, tableEntries_length, pow_two]

private def computeRelaxation (K pmin dmin cap γ : ℚ) (J : ℕ) : ArithmeticWork ℚ :=
  let factor := binary (· + ·) (exact 6) (binary (· * ·) (exact 2) (binary (· + ·) (exact 3) (exact K)))
  let ratio := binary (· / ·) (binary (· * ·) (exact pmin) (exact dmin))
    (binary (· * ·) (unary (fun j : ℕ => (j : ℚ)) (exact J)) (power K 2))
  let cut := binary (· / ·) (exact γ) (binary (· * ·) (exact 4) factor)
  let cut4 : ArithmeticWork ℚ := ⟨(power cut.result 4).result, cut.steps + (power cut.result 4).steps⟩
  binary min (exact cap) (binary (· * ·) ratio cut4)

@[simp] private theorem computeRelaxation_result (K pmin dmin cap γ : ℚ) (J : ℕ) :
    (computeRelaxation K pmin dmin cap γ J).result = zeroFaceRelaxation K pmin dmin cap γ J := by
  simp [computeRelaxation, zeroFaceRepairFactor, zeroFaceRelaxation, binary, unary, exact]

private theorem computeRelaxation_steps (K pmin dmin cap γ : ℚ) (J : ℕ) :
    (computeRelaxation K pmin dmin cap γ J).steps = 17 := by
  norm_num [computeRelaxation, binary, unary, exact]

/-- Compute the two positive budgets. The tests selecting active distortion tables,
the hard-zero count and the cap are included in the constant control cost. -/
def relaxedBudget (I : RationalTwoWayInput) : ArithmeticWork (ℚ × ℚ) :=
  let J := rationalHardZeroCount I.D
  if J = 0 then ⟨rationalRelaxDistortion I.D 1, 6⟩ else
    let p := leastPositive (rationalTableEntries fun x y => I.p (x, y))
    let d := leastPositive I.activeDistortions
    let cap := if I.D.1 = 0 then if I.D.2 = 0 then d.result else I.D.2 else I.D.1
    let t := computeRelaxation (I.k * I.l : ℕ) p.result d.result cap I.tolerance J
    ⟨rationalRelaxDistortion I.D t.result, p.steps + d.steps + t.steps + 16⟩

@[simp] theorem relaxedBudget_result (I : RationalTwoWayInput) :
    (relaxedBudget I).result = I.interiorBudget := by
  by_cases h : rationalHardZeroCount I.D = 0 <;>
    simp [relaxedBudget, RationalTwoWayInput.interiorBudget, RationalTwoWayInput.relaxationStep,
      RationalTwoWayInput.pmin, RationalTwoWayInput.dmin, RationalTwoWayInput.relaxationCap, h]

theorem relaxedBudget_steps (I : RationalTwoWayInput) :
    (relaxedBudget I).steps ≤ 2 * (I.k * I.l + I.k ^ 2 + I.l ^ 2) + 33 := by
  have ha : I.activeDistortions.length ≤ I.k ^ 2 + I.l ^ 2 := by
    unfold RationalTwoWayInput.activeDistortions
    split_ifs <;> simp [tableEntries_length, pow_two, Nat.le_add_left, Nat.le_add_right]
  by_cases h : rationalHardZeroCount I.D = 0
  · simp only [relaxedBudget, if_pos h]
    omega
  · have hp := leastPositive_steps (rationalTableEntries fun x y => I.p (x, y))
    have hd := leastPositive_steps I.activeDistortions
    simp only [tableEntries_length] at hp
    simp only [relaxedBudget, if_neg h, computeRelaxation_steps]
    omega

end ArithmeticWork
end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
