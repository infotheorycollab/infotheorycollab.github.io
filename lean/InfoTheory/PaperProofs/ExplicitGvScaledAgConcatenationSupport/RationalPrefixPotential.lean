import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.LowRateWeightTest
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalSuffixExpectation
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalGreedy
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.WalshAndCollision

/-! Exact finite evaluation of the low-rate conditional-expectation potential. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- The number of ones already determined by the selected columns. -/
def prefixColumnWeight {k : ℕ} (a : Fin k → ZMod 2)
    (columns : List (Fin k → ZMod 2)) : ℕ :=
  columns.countP fun column => decide (dotProduct a column ≠ 0)

@[simp]
theorem prefixColumnWeight_append {k : ℕ} (a : Fin k → ZMod 2)
    (columns : List (Fin k → ZMod 2)) (column : Fin k → ZMod 2) :
    prefixColumnWeight a (columns ++ [column]) =
      prefixColumnWeight a columns + (if dotProduct a column = 0 then 0 else 1) := by
  simp [prefixColumnWeight, List.countP_append]

/-- A nonzero row pairs columns of opposite dot product by translating along
a coordinate where the row is one. -/
theorem uniformBinaryColumn_average {k : ℕ} (a : Fin k → ZMod 2) (ha : a ≠ 0) (v₀ v₁ : ℚ) :
    (∑ column : Fin k → ZMod 2, if dotProduct a column = 0 then v₀ else v₁) /
      ((2 : ℚ) ^ k) = (v₀ + v₁) / 2 := by
  classical
  have hCoord : ∃ i, a i ≠ 0 := by
    by_contra! hn
    exact ha (funext hn)
  obtain ⟨i, hi⟩ := hCoord
  have hi1 : a i = 1 := by
    exact (zmod2_cases (a i)).resolve_left hi
  let e : Fin k → ZMod 2 := Pi.single i 1
  let score := fun column : Fin k → ZMod 2 =>
    if dotProduct a column = 0 then v₀ else v₁
  have hShift (column : Fin k → ZMod 2) :
      dotProduct a (column + e) = dotProduct a column + 1 := by
    rw [dotProduct_add, show dotProduct a e = 1 by
      simp only [e, dotProduct_single, mul_one, hi1]]
  have hPair (column : Fin k → ZMod 2) : score column + score (column + e) = v₀ + v₁ := by
    dsimp only [score]
    rw [hShift]
    rcases zmod2_cases (dotProduct a column) with h | h <;> rw [h]
    · simp
    · have hTwo : (1 : ZMod 2) + 1 = 0 := by decide
      simp [hTwo, add_comm]
  have hSum : ∑ column, score (column + e) = ∑ column, score column :=
    Equiv.sum_comp (Equiv.addRight e) score
  have hDouble : (∑ column, score column) + (∑ column, score column) =
      (2 : ℚ) ^ k * (v₀ + v₁) := by
    calc
      _ = ∑ column : Fin k → ZMod 2, (score column + score (column + e)) := by
        rw [sum_add_distrib, hSum]
      _ = _ := by
        simp only [hPair, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  change (∑ column, score column) / ((2 : ℚ) ^ k) = (v₀ + v₁) / 2
  apply (div_eq_iff (by positivity : (2 : ℚ) ^ k ≠ 0)).2
  linarith only [hDouble, show (v₀ + v₁) / 2 * (2 : ℚ) ^ k =
    (2 : ℚ) ^ k * (v₀ + v₁) / 2 by ring]

/-- Rational version of the reciprocal Walsh normalization `(Q U)⁻¹`. -/
def lowRateNormalizer (k m : ℕ) (s : ℚ) : ℚ :=
  (((2 : ℚ) ^ k) * ((1 + s) ^ m)⁻¹)⁻¹

/-- The conditional Walsh contribution and expected penalty for one nonzero row. -/
def lowRateConditionalRow (k m : ℕ) (s : ℚ) (remaining weight : ℕ) : ℚ :=
  let z := (1 - s) / (1 + s)
  lowRateNormalizer k m s * z ^ weight * ((1 + z) / 2) ^ remaining +
    fairSuffixExpectation (fun w => if lowRateBadWeight k m w then 1 else 0) remaining weight

private theorem lowRateConditionalRow_succ (k m : ℕ) (s : ℚ) (remaining weight : ℕ) :
    (lowRateConditionalRow k m s remaining weight +
      lowRateConditionalRow k m s remaining (weight + 1)) / 2 =
      lowRateConditionalRow k m s (remaining + 1) weight := by
  simp only [lowRateConditionalRow, fairSuffixExpectation_succ, pow_succ]
  ring

/-- The conditional Walsh contribution plus the expected number of
low-weight rows, evaluated using only rational arithmetic. -/
def lowRatePrefixPotential {k : ℕ} (m : ℕ) (s : ℚ)
    (columns : List (Fin k → ZMod 2)) : ℚ :=
  lowRateNormalizer k m s - 1 +
    ∑ a ∈ univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
      lowRateConditionalRow k m s (m - columns.length) (prefixColumnWeight a columns)

/-- At the empty prefix, the Walsh term is the expected dual weight sum,
and each nonzero row contributes the same binomial probability. -/
theorem lowRatePrefixPotential_empty (k m : ℕ) {s : ℚ} (hs : 1 + s ≠ 0) :
    lowRatePrefixPotential (k := k) m s [] =
      (((2 : ℚ) ^ k) * ((1 + s) ^ m)⁻¹)⁻¹ - ((2 : ℚ) ^ k)⁻¹ +
        (((2 : ℚ) ^ k) - 1) * fairSuffixExpectation
          (fun w => if lowRateBadWeight k m w then 1 else 0) m 0 := by
  let rows := (univ : Finset (Fin k → ZMod 2)).filter (· ≠ 0)
  have hCard : (rows.card : ℚ) = (2 : ℚ) ^ k - 1 := by
    have hRows : rows = univ.erase 0 := by ext a; simp [rows]
    rw [hRows, card_erase_of_mem (mem_univ _), card_univ]
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))), Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat]
  have hMean : (1 + (1 - s) / (1 + s)) / 2 = (1 + s)⁻¹ := by
    field_simp [hs] <;> ring
  have hNorm : lowRateNormalizer k m s * ((1 + s) ^ m)⁻¹ = ((2 : ℚ) ^ k)⁻¹ := by
    unfold lowRateNormalizer
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (inv_ne_zero (pow_ne_zero m hs)), mul_one]
  change lowRateNormalizer k m s - 1 + ∑ a ∈ rows,
    lowRateConditionalRow k m s (m - ([] : List (Fin k → ZMod 2)).length) (prefixColumnWeight a []) = _
  simp only [List.length_nil, Nat.sub_zero, prefixColumnWeight, List.countP_nil,
    lowRateConditionalRow, pow_zero, mul_one, hMean, inv_pow, hNorm, sum_const, nsmul_eq_mul, hCard]
  change lowRateNormalizer k m s - 1 + _ = lowRateNormalizer k m s - _ + _
  have hQ : (2 : ℚ) ^ k ≠ 0 := by positivity
  field_simp [hQ] <;> ring

/-- Averaging the exact scores of all choices for the next column recovers
the parent score. The claim applies to any rational tilt. -/
theorem lowRatePrefixPotential_average {k m : ℕ} (s : ℚ)
    (columns : List (Fin k → ZMod 2)) (hLength : columns.length < m) :
    (∑ column : Fin k → ZMod 2, lowRatePrefixPotential m s (columns ++ [column])) /
      ((2 : ℚ) ^ k) = lowRatePrefixPotential m s columns := by
  let rows := univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)
  let base := lowRateNormalizer k m s - 1
  let remaining := m - (columns.length + 1)
  let child := fun a column : Fin k → ZMod 2 =>
    lowRateConditionalRow k m s (m - (columns ++ [column]).length)
      (prefixColumnWeight a (columns ++ [column]))
  let parent := fun a : Fin k → ZMod 2 =>
    lowRateConditionalRow k m s (m - columns.length) (prefixColumnWeight a columns)
  have hRem : m - columns.length = remaining + 1 := by dsimp only [remaining]; omega
  have hRow (a : Fin k → ZMod 2) (ha : a ∈ rows) :
      (∑ column, child a column) / ((2 : ℚ) ^ k) = parent a := by
    let weight := prefixColumnWeight a columns
    have ha0 : a ≠ 0 := (mem_filter.mp ha).2
    have hChild (column : Fin k → ZMod 2) :
        child a column = if dotProduct a column = 0 then
          lowRateConditionalRow k m s remaining weight
        else lowRateConditionalRow k m s remaining (weight + 1) := by
      by_cases hb : dotProduct a column = 0 <;>
        simp [child, remaining, weight, prefixColumnWeight_append, hb]
    rw [sum_congr rfl (fun column _ => hChild column)]
    rw [uniformBinaryColumn_average a ha0, lowRateConditionalRow_succ]
    change lowRateConditionalRow k m s (remaining + 1) weight =
      lowRateConditionalRow k m s (m - columns.length) weight
    rw [hRem]
  have hBase : (∑ _column : Fin k → ZMod 2, base) / ((2 : ℚ) ^ k) = base := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  change (∑ column : Fin k → ZMod 2, (base + ∑ a ∈ rows, child a column)) / ((2 : ℚ) ^ k) =
    base + (∑ a ∈ rows, parent a)
  rw [sum_add_distrib, add_div, hBase, sum_comm, sum_div]
  exact congrArg (fun x => base + x) (sum_congr rfl hRow)

/-- Read a binary index as a generator column. -/
def lowRateColumnEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight fun _ => (ZMod.finEquiv 2).toEquiv)

/-- The columns selected by exact rational conditional expectation. -/
def lowRateGreedyColumns (k m : ℕ) (s : ℚ) : List (Fin k → ZMod 2) :=
  let readColumn := lowRateColumnEquiv k
  let score := fun columns : List (Fin (2 ^ k)) =>
    lowRatePrefixPotential m s (columns.map readColumn)
  (rationalGreedyExtend (by positivity) score m []).map readColumn

/-- The deterministic scan returns a complete column list with potential at
most the initial conditional expectation. -/
theorem lowRateGreedyColumns_spec (k m : ℕ) (s : ℚ) :
    (lowRateGreedyColumns k m s).length = m ∧
      lowRatePrefixPotential m s (lowRateGreedyColumns k m s) ≤
        lowRatePrefixPotential (k := k) m s [] := by
  let readColumn := lowRateColumnEquiv k
  let score := fun columns : List (Fin (2 ^ k)) =>
    lowRatePrefixPotential m s (columns.map readColumn)
  have hAverage (columns : List (Fin (2 ^ k))) (hlen : columns.length < m) :
      (∑ j : Fin (2 ^ k), score (columns ++ [j])) / (((2 : ℕ) ^ k : ℕ) : ℚ) ≤ score columns := by
    have hSum : (∑ j : Fin (2 ^ k), score (columns ++ [j])) =
        ∑ column : Fin k → ZMod 2, lowRatePrefixPotential m s (columns.map readColumn ++ [column]) := by
      simpa only [score, List.map_append, List.map_cons, List.map_nil] using
        (readColumn.sum_comp fun column => lowRatePrefixPotential m s (columns.map readColumn ++ [column]))
    rw [hSum, Nat.cast_pow, Nat.cast_ofNat]
    exact (lowRatePrefixPotential_average s (columns.map readColumn)
      (by simpa only [List.length_map] using hlen)).le
  obtain ⟨hLength, hScore⟩ := rationalGreedyExtend_spec (by positivity) score hAverage m [] (by simp)
  refine ⟨?_, hScore⟩
  simpa only [lowRateGreedyColumns, List.length_map, List.length_nil, zero_add] using hLength

/-- Counting the nonzero dot products of a matrix's columns gives its
encoded row weight. -/
theorem prefixColumnWeight_of_matrix {k m : ℕ} (a : Fin k → ZMod 2)
    (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    prefixColumnWeight a (List.ofFn fun j : Fin m => fun i : Fin k => G i j) =
      hammingWt (innerEncode G a) := by
  simp only [prefixColumnWeight, List.countP_ofFn, decide_eq_true_eq, hammingWt,
    innerEncode, Matrix.vecMul]
  apply congrArg Finset.card
  exact Finset.filter_congr fun _ _ => Iff.rfl

/-- At a completed prefix the rational score is exactly the printed Walsh
sum plus the number of bad nonzero rows. -/
theorem lowRatePrefixPotential_terminal {k m : ℕ} (hm : 0 < m) {s : ℚ}
    (hs : 1 + (s : ℝ) ≠ 0) (G : Matrix (Fin k) (Fin m) (ZMod 2)) :
    (lowRatePrefixPotential m s (List.ofFn fun j : Fin m => fun i : Fin k => G i j) : ℝ) =
      EsVal G (s : ℝ) + ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (hammingWt (innerEncode G a) : ℝ) <
          (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))))).card : ℝ) := by
  classical
  let rows := (Finset.univ : Finset (Fin k → ZMod 2)).filter (· ≠ 0)
  let w := fun a => hammingWt (innerEncode G a)
  let z := zParam (s : ℝ)
  let M := (((2 : ℝ) ^ k) * UParam m (s : ℝ))⁻¹
  let bad := fun a : Fin k → ZMod 2 => lowRateBadWeight k m (w a) = true
  have hRows : rows = Finset.univ.erase 0 := by
    ext a
    simp [rows]
  have hWalsh : M * (1 + ∑ a ∈ rows, z ^ w a) - 1 = EsVal G (s : ℝ) := by
    have hSplit := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin k → ZMod 2)))
      (f := fun a => z ^ w a) (Finset.mem_univ 0)
    have hZero : z ^ w 0 = 1 := by simp [w, innerEncode, hammingWt_zero]
    rw [← hRows, hZero, add_comm] at hSplit
    rw [hSplit]
    have hIdentity := lemma1_walsh_Z G hs
    have hQ : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hU : UParam m (s : ℝ) ≠ 0 := inv_ne_zero (pow_ne_zero m hs)
    change ((2 : ℝ) ^ k)⁻¹ * ∑ a, z ^ w a = UParam m (s : ℝ) * (1 + EsVal G (s : ℝ)) at hIdentity
    dsimp only [M]
    rw [mul_inv, mul_right_comm, hIdentity]
    field_simp [hU] <;> ring
  have hBad : (∑ a ∈ rows, if bad a then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (w a : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ))))).card : ℝ) := by
    have hFilter : rows.filter bad = Finset.univ.filter (fun a : Fin k → ZMod 2 =>
        a ≠ 0 ∧ (w a : ℝ) < (m : ℝ) * (1 / 2 - Real.sqrt ((k : ℝ) / (m : ℝ)))) := by
      ext a
      simp [rows, bad, lowRateBadWeight_iff hm]
    rw [← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hScore : (lowRatePrefixPotential m s
      (List.ofFn fun j : Fin m => fun i : Fin k => G i j) : ℝ) =
      M - 1 + ∑ a ∈ rows, (M * z ^ w a + if bad a then 1 else 0) := by
    simp only [lowRatePrefixPotential, List.length_ofFn, Nat.sub_self,
      prefixColumnWeight_of_matrix, lowRateConditionalRow, fairSuffixExpectation_zero,
      pow_zero, mul_one, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_pow, apply_ite, Rat.cast_zero, lowRateNormalizer, Rat.cast_inv, Rat.cast_div,
      Rat.cast_ofNat, UParam, zParam, rows, M, z, w, bad]
  rw [hScore, Finset.sum_add_distrib, ← Finset.mul_sum, hBad, ← hWalsh]
  ring

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``prefixColumnWeight, ``prefixColumnWeight_append,
      ``uniformBinaryColumn_average, ``lowRateNormalizer, ``lowRateConditionalRow,
      ``lowRatePrefixPotential, ``lowRatePrefixPotential_empty,
      ``lowRatePrefixPotential_average,
      ``lowRateColumnEquiv, ``lowRateGreedyColumns, ``lowRateGreedyColumns_spec,
      ``prefixColumnWeight_of_matrix, ``lowRatePrefixPotential_terminal] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
