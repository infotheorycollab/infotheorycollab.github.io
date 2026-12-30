import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Root

/-!
# Sharpness of the interval: two and three items

* For `p > U`, testing two items individually (cost `2`) beats `P_2 = 2 - q² + p`.
* For `p < R`, the three-item tree (test all three; on a positive answer test one item, then
  continue pairwise) costs `C_3 = P_3 + q(1 - 2q²) < P_3`.
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset Real

/-- Individual testing of two items. -/
def indTree2 : Tree 2 := .node {0} (.node {1} .leaf .leaf) (.node {1} .leaf .leaf)

/-- Test all three items; if positive test item `0`; a negative answer leaves the positive pair
`{1,2}`, resolved by testing `1`; a positive answer leaves two fresh items, tested pairwise. -/
def triTree : Tree 3 :=
  .node {0, 1, 2} .leaf (.node {0} (.node {1} .leaf (.node {2} .leaf .leaf))
    (.node {1, 2} .leaf (.node {1} .leaf (.node {2} .leaf .leaf))))

lemma cons_two' {m : ℕ} (a : Bool) (f : Fin (m + 2) → Bool) :
    (Fin.cons a f : Fin (m + 3) → Bool) 2 = f 1 := rfl

lemma cons_one' {m : ℕ} (a : Bool) (f : Fin (m + 1) → Bool) :
    (Fin.cons a f : Fin (m + 2) → Bool) 1 = f 0 := rfl

lemma indTree2_identifies : Identifies (univ : Finset (Word 2)) indTree2 := by
  rw [identifies_iff_transcript]; decide

lemma triTree_identifies : Identifies (univ : Finset (Word 3)) triTree := by
  rw [identifies_iff_transcript]; decide

lemma indTree2_cost (p : ℝ) : cost p (univ : Finset (Word 2)) indTree2 = 2 := by
  simp only [cost_eq_sum_depth, sum_word_succ, sum_word_zero, wt, Fin.prod_univ_succ,
    Fin.prod_univ_zero, indTree2, depth]
  simp [bf, Fin.cons_zero, Fin.cons_succ, cons_two', cons_one']
  ring

/-- The three-item cost `C_3 = 1 + (1 - q³) + p P_2 + (q - q³)(1 + 1/(1+q))`, written out using
`(q - q³)/(1 + q) = q p`. -/
lemma triTree_cost (p : ℝ) : cost p (univ : Finset (Word 3)) triTree
    = 1 + (1 - (1 - p) ^ 3) + p * (2 - (1 - p) ^ 2 + p) + ((1 - p) - (1 - p) ^ 3)
      + (1 - p) * p := by
  simp only [cost_eq_sum_depth, sum_word_succ, sum_word_zero, wt, Fin.prod_univ_succ,
    Fin.prod_univ_zero, triTree, depth]
  simp [bf, Fin.cons_zero, Fin.cons_succ, cons_two', cons_one']
  ring

lemma triTree_cost' {p : ℝ} (hp : p < 2) : cost p (univ : Finset (Word 3)) triTree
    = 1 + (1 - (1 - p) ^ 3) + p * Pn p 2 + ((1 - p) - (1 - p) ^ 3) * (1 + 1 / (1 + (1 - p))) := by
  have h : (1 + (1 - p)) ≠ 0 := by intro h; linarith
  rw [triTree_cost, Pn_rec hp 0, Pn_one hp, Pn_zero]
  field_simp; ring

/-- Equation (triple): `C_3 - P_3 = q (1 - 2 q²)`. -/
theorem triTree_gap {p : ℝ} (hp : p < 2) :
    cost p (univ : Finset (Word 3)) triTree - Pn p 3 = (1 - p) * (1 - 2 * (1 - p) ^ 2) := by
  have h : (1 + (1 - p)) ≠ 0 := by intro h; linarith
  rw [triTree_cost]
  unfold Pn KK Wc cc
  field_simp; ring

/-- `P_2 - 2 = p - q²`. -/
theorem P2_gap {p : ℝ} (hp : p < 2) : Pn p 2 - cost p (univ : Finset (Word 2)) indTree2
    = p - (1 - p) ^ 2 := by
  rw [indTree2_cost, Pn_rec hp 0, Pn_one hp, Pn_zero]; ring

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
