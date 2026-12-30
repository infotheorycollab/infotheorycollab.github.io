import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.PermBound

/-! # Letter sums as averages over the empirical type -/

open scoped BigOperators
open Classical InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

lemma sum_letters_eq {m : ℕ} (hm : 0 < m) (c : Fin m → X) (h : X → ℝ) :
    ∑ i, h (c i) = m * ∑ x, (empiricalType hm c).pmf x * h x := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  calc ∑ i, h (c i) = ∑ x, ∑ i ∈ Finset.univ.filter (fun i => c i = x), h (c i) :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ x, (typeCount c x : ℝ) * h x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [typeCount_eq_filter, ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        change _ = (m : ℝ) * ((typeCount c x : ℝ) / (m : ℝ) * h x)
        field_simp

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
