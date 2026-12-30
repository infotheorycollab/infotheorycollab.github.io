import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.CostGrid
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.RationalSourceSupport
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart3a

/-! Executable evaluation of a bounded nested-chain tuple. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private theorem finset_inf_error {I A : Type*} [Fintype I] [Nonempty I] [LinearOrder A]
    (lift : A → ℝ) (hlift : Monotone lift) {r : I → A} {f : I → ℝ}
    {ε : ℝ} (h : ∀ i, |lift (r i) - f i| ≤ ε) :
    |lift (Finset.univ.inf' Finset.univ_nonempty r) - Finset.univ.inf' Finset.univ_nonempty f| ≤ ε := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty r
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  have hfi : Finset.univ.inf' Finset.univ_nonempty f ≤ f i := Finset.inf'_le f (Finset.mem_univ i)
  have hrj : lift (Finset.univ.inf' Finset.univ_nonempty r) ≤ lift (r j) :=
    hlift (Finset.inf'_le r (Finset.mem_univ j))
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [hi]
    linarith [(abs_le.mp (h i)).1]
  · rw [hj]
    linarith [(abs_le.mp (h j)).2]

section

variable {k m B : ℕ} {X : Type} {Y : Fin k → Type}
variable [Fintype X] [DecidableEq X] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

local notation "Ω" => NestedParameterJoint (X := X) (Y := Y) m B

/-- Evaluate the coordinates of the parameter tuple with rational conditional entropies. -/
def rationalNestedTuple (q : Ω → ℚ) (c : Fin (m + 2) → ℚ) (t : ℚ) : Fin (k + 1) → ℚ :=
  Fin.cases (c (Fin.last (m + 1))) (fun j =>
    Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
      rationalMappedCondEntropyAt q (fun u : Ω => (u.2.2 j, stageValFlat s u)) t + c s)

theorem rationalNestedTuple_error (Q : ProbDist Ω) {q : Ω → ℚ}
    (hq : ∀ u, (q u : ℝ) = Q.pmf u) (c : Fin (m + 2) → ℚ) {t : ℚ} (ht : 0 < t)
    (i : Fin (k + 1)) :
    |(rationalNestedTuple q c t i : ℝ) -
      nestedParameterTuple m B (Q.pmf, fun s => (c s : ℝ)) i| ≤ (t : ℝ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [rationalNestedTuple, nestedParameterTuple, show 0 ≤ (t : ℝ) by exact_mod_cast ht.le]
  · simp only [rationalNestedTuple, nestedParameterTuple, Fin.cases_succ, condEntropyFun_eq_condEntropy]
    have hLift : Monotone (fun r : ℚ => (r : ℝ)) := by
      intro a b hab
      change (a : ℝ) ≤ (b : ℝ)
      exact_mod_cast hab
    refine finset_inf_error _ hLift fun s => ?_
    rw [Rat.cast_add, add_sub_add_right_eq_sub]
    exact rationalMappedCondEntropyAt_error Q hq _ ht

/-- Approximate a signed score with a common entropy precision chosen from the weight norm. -/
def rationalNestedScore (q : Ω → ℚ) (c : Fin (m + 2) → ℚ) (w : Fin (k + 1) → ℚ) (ε : ℚ) : ℚ :=
  ∑ i : Fin (k + 1), w i * rationalNestedTuple q c (ε / (1 + ∑ j, |w j|)) i

theorem rationalNestedScore_error (Q : ProbDist Ω) {q : Ω → ℚ}
    (hq : ∀ u, (q u : ℝ) = Q.pmf u) (c : Fin (m + 2) → ℚ) (w : Fin (k + 1) → ℚ)
    {ε : ℚ} (hε : 0 < ε) :
    |(rationalNestedScore q c w ε : ℝ) -
      dot (fun i => (w i : ℝ)) (nestedParameterTuple m B (Q.pmf, fun s => (c s : ℝ)))| ≤ (ε : ℝ) := by
  let A : ℚ := ∑ j : Fin (k + 1), |w j|
  let t := ε / (1 + A)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => abs_nonneg _
  have ht : 0 < t := div_pos hε (by linarith)
  have ht_cast : (t : ℝ) =
      (ε : ℝ) / (1 + ∑ j : Fin (k + 1), |(w j : ℝ)|) := by push_cast [t, A]; rfl
  simp only [rationalNestedScore, Rat.cast_sum, Rat.cast_mul, dot, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i : Fin (k + 1), |(w i : ℝ)| * (t : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (rationalNestedTuple_error Q hq c ht i) (abs_nonneg _))
    _ ≤ _ := by
      rw [← Finset.sum_mul, ht_cast, ← mul_div_assoc]
      have h0 : 0 ≤ ∑ j : Fin (k + 1), |(w j : ℝ)| := Finset.sum_nonneg fun j _ => abs_nonneg _
      exact (div_le_iff₀ (by linarith)).2 (by nlinarith [show (0 : ℝ) ≤ ε by exact_mod_cast hε.le])

/-- Uniform variation of the tuple coordinates under joint-table and cost rounding. -/
theorem nestedTuple_grid_modulus (P Q : ProbDist Ω) (a b : Fin (m + 2) → ℝ)
    {t : ℝ} (ht : 0 < t) (hPQ : 2 * tvDistance P Q ≤ t * t)
    (hCost : ∀ s, |a s - b s| ≤ t) (i : Fin (k + 1)) :
    |nestedParameterTuple m B (P.pmf, a) i - nestedParameterTuple m B (Q.pmf, b) i| ≤
      Fin.cases 1 (fun j => 4 * ((Fintype.card (Y j × (Unit ⊕ Fin B ⊕ X)) : ℝ) +
        Fintype.card (Unit ⊕ Fin B ⊕ X)) + 1) i * t := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [nestedParameterTuple] using hCost (Fin.last (m + 1))
  · simp only [nestedParameterTuple, Fin.cases_succ]
    refine finset_inf_error id monotone_id fun s => ?_
    simp only [id_eq, condEntropyFun_eq_condEntropy, add_sub_add_comm]
    have hEnt := condEntropy_grid_modulus (fun u : Ω => (u.2.2 j, stageValFlat s u)) P Q ht hPQ
    exact (abs_add_le _ _).trans ((add_le_add hEnt (hCost s)).trans_eq (by ring))

end

open Lean in
run_cmd do
  for result in #[``rationalNestedTuple_error, ``rationalNestedScore_error, ``nestedTuple_grid_modulus] do
    let axioms ← collectAxioms result
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {result}: {axioms}"

end InfoTheory.PaperProofs.FourSourceEntropyBinning
