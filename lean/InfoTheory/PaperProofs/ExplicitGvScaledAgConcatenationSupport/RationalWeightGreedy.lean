import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.RationalPrefixPotential

/-! Rational conditional expectation for any additive objective on nonzero row weights. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- A constant plus the exact expected contribution of each nonzero row. -/
def weightPrefixScore {k : ℕ} (m : ℕ) (base : ℚ) (value : ℕ → ℚ)
    (columns : List (Fin k → ZMod 2)) : ℚ :=
  base + ∑ a ∈ univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0),
    fairSuffixExpectation value (m - columns.length) (prefixColumnWeight a columns)

theorem weightPrefixScore_average {k m : ℕ} (base : ℚ) (value : ℕ → ℚ)
    (columns : List (Fin k → ZMod 2)) (hlen : columns.length < m) :
    (∑ c : Fin k → ZMod 2, weightPrefixScore m base value (columns ++ [c])) / (2 : ℚ) ^ k =
      weightPrefixScore m base value columns := by
  let remaining := m - (columns.length + 1)
  have hRemain : m - columns.length = remaining + 1 := by dsimp only [remaining]; omega
  unfold weightPrefixScore
  rw [sum_add_distrib, add_div]
  have hBase : (∑ _c : Fin k → ZMod 2, base) / (2 : ℚ) ^ k = base := by
    simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [hBase, sum_comm (s := univ) (t := univ.filter (· ≠ 0)), sum_div, hRemain]
  apply congrArg (fun x => base + x)
  refine sum_congr rfl fun a ha => ?_
  let w := prefixColumnWeight a columns
  have hChild (c : Fin k → ZMod 2) :
      fairSuffixExpectation value (m - (columns ++ [c]).length) (prefixColumnWeight a (columns ++ [c])) =
      if dotProduct a c = 0 then fairSuffixExpectation value remaining w
      else fairSuffixExpectation value remaining (w + 1) := by
    by_cases hb : dotProduct a c = 0 <;> simp [hb, remaining, w]
  rw [sum_congr rfl (fun c _ => hChild c), uniformBinaryColumn_average a (mem_filter.mp ha).2,
    fairSuffixExpectation_succ]

/-- Select the complete matrix by scanning the rational scores of the candidate columns. -/
def weightGreedyIndices (k m : ℕ) (base : ℚ) (value : ℕ → ℚ) : List (Fin (2 ^ k)) :=
  rationalGreedyExtend (by positivity)
    (fun columns => weightPrefixScore m base value (columns.map (lowRateColumnEquiv k))) m []

theorem weightGreedyIndices_spec (k m : ℕ) (base : ℚ) (value : ℕ → ℚ) :
    let indices := weightGreedyIndices k m base value
    indices.length = m ∧
      weightPrefixScore m base value (indices.map (lowRateColumnEquiv k)) ≤
        weightPrefixScore (k := k) m base value [] := by
  let decode := lowRateColumnEquiv k
  let score := fun columns : List (Fin (2 ^ k)) => weightPrefixScore m base value (columns.map decode)
  have hAvg (columns : List (Fin (2 ^ k))) (hlen : columns.length < m) :
      (∑ j : Fin (2 ^ k), score (columns ++ [j])) / (((2 : ℕ) ^ k : ℕ) : ℚ) ≤ score columns := by
    have hEq : (∑ j : Fin (2 ^ k), score (columns ++ [j])) =
        ∑ c : Fin k → ZMod 2, weightPrefixScore m base value (columns.map decode ++ [c]) := by
      simpa only [score, List.map_append, List.map_cons, List.map_nil] using
        (decode.sum_comp fun c => weightPrefixScore m base value (columns.map decode ++ [c]))
    rw [hEq, Nat.cast_pow, Nat.cast_ofNat]
    exact (weightPrefixScore_average base value (columns.map decode) (by simpa using hlen)).le
  simpa only [weightGreedyIndices, score, decode, List.length_nil, List.map_nil, zero_add] using
    rationalGreedyExtend_spec (by positivity) score hAvg m [] (by simp)

def weightGreedyMatrix (k m : ℕ) (base : ℚ) (value : ℕ → ℚ) : Matrix (Fin k) (Fin m) (ZMod 2) :=
  let indices := weightGreedyIndices k m base value
  fun i j => lowRateColumnEquiv k (indices.get (Fin.cast (weightGreedyIndices_spec k m base value).1.symm j)) i

/-- The terminal weight objective of the generated matrix is bounded by the binomial score. -/
theorem weightGreedyMatrix_spec (k m : ℕ) (base : ℚ) (value : ℕ → ℚ) :
    let G := weightGreedyMatrix k m base value
    base + ∑ a ∈ univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0), value (hammingWt (innerEncode G a)) ≤
      base + ((2 : ℚ) ^ k - 1) * fairSuffixExpectation value m 0 := by
  intro G
  let indices := weightGreedyIndices k m base value
  have hCols : (List.ofFn fun j : Fin m => fun i : Fin k => G i j) = indices.map (lowRateColumnEquiv k) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, indices, (weightGreedyIndices_spec k m base value).1]
    · intro j hj hBound
      rw [List.getElem_ofFn, List.getElem_map]
      rfl
  have hCard : ((univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)).card : ℚ) = (2 : ℚ) ^ k - 1 := by
    have hRows : (univ.filter (fun a : Fin k → ZMod 2 => a ≠ 0)) = univ.erase 0 := by ext a; simp
    rw [hRows, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < (2 : ℕ))), Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hScore := (weightGreedyIndices_spec k m base value).2
  change weightPrefixScore m base value (indices.map (lowRateColumnEquiv k)) ≤ _ at hScore
  rw [← hCols] at hScore
  have hNil (a : Fin k → ZMod 2) : prefixColumnWeight a [] = 0 := rfl
  simpa only [weightPrefixScore, List.length_ofFn, Nat.sub_self, fairSuffixExpectation_zero,
    prefixColumnWeight_of_matrix, List.length_nil, Nat.sub_zero, hNil,
    sum_const, nsmul_eq_mul, hCard] using hScore

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``weightPrefixScore_average, ``weightGreedyIndices_spec, ``weightGreedyMatrix_spec] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
