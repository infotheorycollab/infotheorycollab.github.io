import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.AlgorithmScanCounts
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyRationalScore

/-! Polynomial term counts for rational score evaluation. -/

open Finset

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Each frequency uses two exponential sums and one cosine sum per
generator. Two arctangent sums give the argument of each cosine sum. -/
def cayleyScoreTermCount (q degree bits prefixLength : ℕ) : ℕ :=
  (Icc 1 (q - 1)).card *
    (4 * cayleyTaylorHalfTerms (3 * degree) bits +
      prefixLength * (cayleyTaylorHalfTerms (10 * q) (bits + 1) + 2 * (bits + q + 8)))

/-- Counting every candidate in every iteration gives a polynomial bound even
when each score is evaluated anew. -/
theorem cayleyGreedy_total_terms_le (q degree prefixLength : ℕ) (hPrefix : prefixLength ≤ degree) :
    (degree * q) * cayleyScoreTermCount q degree (q + 8 * degree + 5) prefixLength ≤
      1034 * (q + degree + 1) ^ 6 := by
  let A := q + degree + 1
  let bits := q + 8 * degree + 5
  have hA : 1 ≤ A := by dsimp only [A]; omega
  have hQ : q ≤ A := by dsimp only [A]; omega
  have hd : degree ≤ A := by dsimp only [A]; omega
  have hP : prefixLength ≤ A := hPrefix.trans hd
  have hBits : bits ≤ 8 * A := by dsimp only [bits, A]; omega
  have hAsq : A ≤ A ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hExp : cayleyTaylorHalfTerms (3 * degree) bits ≤ 200 * A ^ 2 := by
    unfold cayleyTaylorHalfTerms
    apply max_le
    · calc
        _ ≤ 2 * (3 * A) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hd) 2)
        _ = 18 * A ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    · omega
  have hCos : cayleyTaylorHalfTerms (10 * q) (bits + 1) ≤ 200 * A ^ 2 := by
    unfold cayleyTaylorHalfTerms
    apply max_le
    · calc
        _ ≤ 2 * (10 * A) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 10 hQ) 2)
        _ = _ := by ring
    · omega
  have hArctan : 2 * (bits + q + 8) ≤ 34 * A ^ 2 := by omega
  have hRows : (Icc 1 (q - 1)).card ≤ A := by rw [Nat.card_Icc]; omega
  have hInside : 4 * cayleyTaylorHalfTerms (3 * degree) bits +
      prefixLength * (cayleyTaylorHalfTerms (10 * q) (bits + 1) + 2 * (bits + q + 8)) ≤ 1034 * A ^ 3 := by
    have h1 := Nat.mul_le_mul_left 4 hExp
    have h2 := Nat.mul_le_mul hP (Nat.add_le_add hCos hArctan)
    have h3 := Nat.mul_le_mul_left (A ^ 2) hA
    nlinarith only [h1, h2, h3]
  have hScore : cayleyScoreTermCount q degree bits prefixLength ≤ 1034 * A ^ 4 := by
    unfold cayleyScoreTermCount
    exact (Nat.mul_le_mul hRows hInside).trans_eq (by ring)
  have hCalls : degree * q ≤ A ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hd hQ
  exact (Nat.mul_le_mul hCalls hScore).trans_eq (by dsimp only [A]; ring)

/-- The actual graph construction scans exactly one score per candidate at
each step. Counting the Taylor terms at the maximal prefix gives a polynomial
bound for this same construction. -/
theorem cayleyRationalGenerators_count {q : ℕ} (hq : 0 < q) (threshold approxTilt : ℚ) :
    let degree := (2 : ℕ) ^ cayleyDegreeExponent threshold
    let bits := q + 8 * degree + 5
    let counted := rationalGreedyExtendCounted hq (cayleyRationalScore degree approxTilt bits) degree []
    counted.1 = cayleyRationalGenerators hq threshold approxTilt ∧
      counted.2 = degree * q ∧
      counted.2 * cayleyScoreTermCount q degree bits degree ≤ 1034 * (q + degree + 1) ^ 6 := by
  intro degree bits counted
  have hOutput : counted = (cayleyRationalGenerators hq threshold approxTilt, degree * q) :=
    rationalGreedyExtendCounted_eq hq (cayleyRationalScore degree approxTilt bits) degree []
  rw [hOutput]
  exact ⟨rfl, rfl, cayleyGreedy_total_terms_le q degree degree (le_refl _)⟩

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyGreedy_total_terms_le, ``cayleyRationalGenerators_count] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
