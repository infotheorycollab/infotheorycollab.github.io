import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.BlockIndex

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

variable {A B : Type*} [Fintype A] [Fintype B]

theorem equal_laws {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  cases funext h
  rfl

theorem map_equiv_pmf (P : ProbDist A) (e : A ≃ B) (y : B) :
    (P.map e).pmf y = P.pmf (e.symm y) := by
  classical
  simp only [ProbDist.map]
  rw [Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    simp [show e x ≠ y from fun he => hx (e.eq_symm_apply.mpr he)]
  · simp

def gridEquiv (A : Type*) (N k : ℕ) : (Fin (N * k) → A) ≃ (Fin N → Fin k → A) where
  toFun z i j := z (blockSlot i j)
  invFun w t := w (slotBlock t) (slotCopy t)
  left_inv z := funext fun t => congrArg z (blockSlot_index t)
  right_inv w := by
    funext i j
    exact congrArg (fun z : Fin N × Fin k => w z.1 z.2)
      (finProdFinEquiv.symm_apply_apply (i, j))

theorem physical_blocks (P : ProbDist A) (N k : ℕ) :
    (Bridge.iidDist P (N * k)).map (gridEquiv A N k) =
      Bridge.iidDist (Bridge.iidDist P k) N := by
  apply equal_laws
  intro y
  rw [map_equiv_pmf]
  simp only [Bridge.iidDist, gridEquiv, Equiv.coe_fn_mk]
  rw [← Fintype.prod_prod_type (fun q : Fin N × Fin k => P.pmf (y q.1 q.2))]
  exact Fintype.prod_equiv finProdFinEquiv.symm _ _ (fun i => rfl)

def coordinatePairs (A B : Type*) (N : ℕ) : ((Fin N → A) × (Fin N → B)) ≃
    (Fin N → A × B) where
  toFun z i := (z.1 i, z.2 i)
  invFun w := (fun i => (w i).1, fun i => (w i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem coordinate_product_law (P : ProbDist A) (Q : ProbDist B) (N : ℕ) :
    ((Bridge.iidDist P N).prod (Bridge.iidDist Q N)).map (coordinatePairs A B N) =
      Bridge.iidDist (P.prod Q) N := by
  apply equal_laws
  intro y
  rw [map_equiv_pmf]
  simp only [ProbDist.prod, Bridge.iidDist, coordinatePairs, Equiv.coe_fn_symm_mk,
    Finset.prod_mul_distrib]

theorem independent_map_pmf (P : ProbDist A) {N : ℕ} (f : Fin N → A → B)
    (y : Fin N → B) :
    ((Bridge.iidDist P N).map (fun z i => f i (z i))).pmf y =
      ∏ i, (P.map (f i)).pmf (y i) := by
  classical
  unfold ProbDist.map Bridge.iidDist
  dsimp only
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => f i (x i)) = y
  · subst y
    simp
  · rw [if_neg h]
    have hex : ∃ i, f i (x i) ≠ y i := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
