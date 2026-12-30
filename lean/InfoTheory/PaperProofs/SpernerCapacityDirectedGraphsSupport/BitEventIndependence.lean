import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerLemma

/-! Disjoint parts of a finite uniform bit assignment are independent. -/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

set_option maxHeartbeats 600000 in
/-- Independence of events determined by complementary sets of bits. -/
theorem boolProb_independent_of_complementary_supports {X : Type*} [Fintype X]
    (S : Set X) (A B : (X → Bool) → Prop)
    (hA : ∀ u v, Set.EqOn u v S → (A u ↔ A v))
    (hB : ∀ u v, Set.EqOn u v Sᶜ → (B u ↔ B v)) :
    boolProb X (fun ω => A ω ∧ B ω) = boolProb X A * boolProb X B := by
  let C : Set X := Sᶜ
  letI : DecidableEq X := fun x y => Classical.propDecidable (x = y)
  letI : DecidableEq S := fun x y => Classical.propDecidable (x = y)
  letI : DecidableEq C := fun x y => Classical.propDecidable (x = y)
  let eS : S ⊕ C ≃ X := Equiv.Set.sumCompl S
  let e : (S → Bool) × (C → Bool) ≃ (X → Bool) :=
    (Equiv.sumArrowEquivProdArrow S C Bool).symm.trans
      (Equiv.arrowCongr eS (Equiv.refl Bool))
  let FA (u : S → Bool) := A (e (u, fun _ => false))
  let FB (v : C → Bool) := B (e (fun _ => false, v))
  have heA (u : S → Bool) (v : C → Bool) : A (e (u, v)) ↔ FA u := by
    apply hA
    intro x hx
    change e (u, v) (eS (Sum.inl ⟨x, hx⟩)) = e (u, fun _ => false) (eS (Sum.inl ⟨x, hx⟩))
    simp [e]
  have heB (u : S → Bool) (v : C → Bool) : B (e (u, v)) ↔ FB v := by
    apply hB
    intro x hx
    change e (u, v) (eS (Sum.inr ⟨x, hx⟩)) = e (fun _ => false, v) (eS (Sum.inr ⟨x, hx⟩))
    simp [e]
  let ind (P : Prop) : ℝ := @ite ℝ P (Classical.propDecidable P) 1 0
  have hAnd (u : S → Bool) (v : C → Bool) : ind (A (e (u, v)) ∧ B (e (u, v))) =
      ind (FA u) * ind (FB v) := by
    rw [propext (heA u v), propext (heB u v)]
    by_cases hu : FA u <;> by_cases hv : FB v <;> simp [ind, hu, hv]
  have hcard : Fintype.card X = Fintype.card S + Fintype.card C := by
    rw [Fintype.card_congr eS.symm, Fintype.card_sum]
  have hLeft : boolProb X A = boolProb S FA := by
    unfold boolProb boolExpect
    change (∑ ω : X → Bool, ind (A ω)) / (2 : ℝ) ^ Fintype.card X =
      (∑ ω : S → Bool, ind (FA ω)) / (2 : ℝ) ^ Fintype.card S
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Function.comp_apply, heA, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.mul_sum, hcard, pow_add, mul_comm ((2 : ℝ) ^ Fintype.card C),
      mul_div_mul_right _ _ (by positivity)]
  have hRight : boolProb X B = boolProb C FB := by
    unfold boolProb boolExpect
    change (∑ ω : X → Bool, ind (B ω)) / (2 : ℝ) ^ Fintype.card X =
      (∑ ω : C → Bool, ind (FB ω)) / (2 : ℝ) ^ Fintype.card C
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [Function.comp_apply, heB, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [hLeft, hRight]
  unfold boolProb boolExpect
  change (∑ ω : X → Bool, ind (A ω ∧ B ω)) / (2 : ℝ) ^ Fintype.card X =
    ((∑ ω : S → Bool, ind (FA ω)) / (2 : ℝ) ^ Fintype.card S) *
      ((∑ ω : C → Bool, ind (FB ω)) / (2 : ℝ) ^ Fintype.card C)
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Function.comp_apply, hAnd, ← Finset.mul_sum]
  rw [← Finset.sum_mul, hcard, pow_add, div_mul_div_comm]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
