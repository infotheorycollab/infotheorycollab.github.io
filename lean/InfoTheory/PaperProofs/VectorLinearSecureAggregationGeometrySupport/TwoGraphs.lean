import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FivePoints
import Mathlib.Algebra.Polynomial.Roots

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
open ConicModel Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {K : ℕ}

def sample (b : Bool) (t : F) : Fin 3 → F := if b then ![t,1,t^2] else ![t^2,t,1]
def minor (x y : Fin 3 → F) : F := x 1*y 2 - x 2*y 1
def avoids (x : Fin K → Fin 3 → F) : Prop := ∀ i j, i ≠ j → minor (x i) (x j) ≠ 0

lemma quadratic (a b c : F) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    (Finset.univ.filter fun t : F => a*t^2+b*t+c = 0).card ≤ 2 := by
  let P : F[X] := C a * X^2 + C b * X + C c
  have hn : P ≠ 0 := by
    intro hz
    have h0 := congrArg (fun p : F[X] => p.coeff 0) hz
    have h1 := congrArg (fun p : F[X] => p.coeff 1) hz
    have h2 := congrArg (fun p : F[X] => p.coeff 2) hz
    simp [P,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h0 h1 h2
    exact h.elim (fun e => e h2) fun e => e.elim (fun e => e h1) fun e => e h0
  have hd : P.natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · exact (natDegree_C_mul_le _ _).trans (by simp)
    · simp
  refine le_trans (Finset.card_le_card ?_) ((Multiset.toFinset_card_le P.roots).trans
    ((card_roots' P).trans hd))
  intro t ht
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hn).mpr
  simpa [IsRoot,P] using (Finset.mem_filter.mp ht).2

lemma chord_count (b : Bool) (x y : Fin 3 → F) (h : minor x y ≠ 0) :
    (Finset.univ.filter fun t : F => (columns x y (sample b t)).det = 0).card ≤ 2 := by
  let B := x 2*y 0-x 0*y 2
  let C := x 0*y 1-x 1*y 0
  cases b
  · refine le_trans (Finset.card_le_card ?_) (quadratic _ B C (Or.inl h))
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have he := (Finset.mem_filter.mp ht).2
    simp [columns,sample,Matrix.det_fin_three] at he
    unfold minor B C
    linear_combination he
  · refine le_trans (Finset.card_le_card ?_) (quadratic C _ B (Or.inr (Or.inl h)))
    intro t ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have he := (Finset.mem_filter.mp ht).2
    simp [columns,sample,Matrix.det_fin_three] at he
    unfold minor B C
    linear_combination he

lemma projection_count (b : Bool) (x : Fin 3 → F) (h : x 1 ≠ 0 ∨ x 2 ≠ 0) :
    (Finset.univ.filter fun t : F => minor x (sample b t) = 0).card ≤ 2 := by
  cases b
  · simpa [minor,sample,sub_eq_add_neg,add_comm] using quadratic (0:F) (-x 2) (x 1) (by simp;tauto)
  · simpa [minor,sample,sub_eq_add_neg] using quadratic (x 1) 0 (-x 2) (by simp;tauto)

lemma sum_count (n : ℕ) : (∑ i : Fin n, (2+i.val*2)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Fin.sum_univ_castSucc]; simp [ih]; ring

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.TwoGraphs
