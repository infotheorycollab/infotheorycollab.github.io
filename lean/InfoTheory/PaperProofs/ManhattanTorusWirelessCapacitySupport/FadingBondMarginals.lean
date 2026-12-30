import InfoTheory.PaperProofs.ManhattanTorusWirelessCapacitySupport.FadingBondLaw

/-! The product law on any injectively selected family of physical bonds. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity

noncomputable section

variable {E I : Type*} [Fintype E] [Fintype I] [DecidableEq E] [DecidableEq I]

open Classical in
theorem fadingBondAssignment_probability (p : ℝ) (select : I ↪ E) (a : I → Bool) :
    fadingExpectation (fadingBondMass p) (fun ω => if ω ∘ select = a then 1 else 0) = fadingBondMass p a := by
  let on := Finset.univ.filter (fun i => a i = true)
  let off := Finset.univ.filter (fun i => a i = false)
  have hd : Disjoint (on.map select) (off.map select) := by
    apply Finset.disjoint_left.mpr
    intro e heOn heOff
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp heOn
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp heOff
    obtain rfl := select.injective he
    have htrue := (Finset.mem_filter.mp hi).2
    have hfalse := (Finset.mem_filter.mp hj).2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  have hE (ω : E → Bool) : ω ∘ select = a ↔
      (∀ e ∈ on.map select, ω e = true) ∧ (∀ e ∈ off.map select, ω e = false) := by
    simp only [Finset.forall_mem_map, on, off, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun i hi => (congrFun h i).trans hi, fun i hi => (congrFun h i).trans hi⟩
    · intro h
      funext i
      change ω (select i) = a i
      cases hi : a i
      · exact h.2 i hi
      · exact h.1 i hi
  have hmass : fadingBondMass p a = p^on.card * (1-p)^off.card := by
    have hoff : Finset.univ.filter (fun i => ¬ a i = true) = off := by
      ext i
      cases h : a i <;> simp [off, h]
    unfold fadingBondMass
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => a i = true), hoff]
    congr 1
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [fadingBitWeight, (Finset.mem_filter.mp hi).2]
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by simp [fadingBitWeight, (Finset.mem_filter.mp hi).2]
  simp_rw [hE]
  rw [fadingBondExpectation_cylinder p _ _ hd, Finset.card_map, Finset.card_map, hmass]

open Classical in
/-- Restriction to distinct physical coordinates realizes the independent
Bernoulli marginal on the selected labels, for any local observable. -/
theorem fadingBondExpectation_marginal (p : ℝ) (select : I ↪ E) (f : (I → Bool) → ℝ) :
    fadingExpectation (fadingBondMass p) (fun ω => f (ω ∘ select)) = fadingExpectation (fadingBondMass p) f := by
  have hpoint (ω : E → Bool) :
      f (ω ∘ select) = ∑ a : I → Bool, (if ω ∘ select = a then (1 : ℝ) else 0) * f a := by
    symm
    rw [Finset.sum_eq_single (ω ∘ select)]
    · simp
    · intro a _ ha
      simp [ha.symm]
    · simp
  calc
    _ = ∑ ω : E → Bool, ∑ a : I → Bool,
        (fadingBondMass p ω * (if ω ∘ select = a then (1 : ℝ) else 0)) * f a := by
      unfold fadingExpectation
      simp_rw [hpoint, Finset.mul_sum, mul_assoc]
    _ = ∑ a : I → Bool, (fadingExpectation (fadingBondMass p)
        (fun ω => if ω ∘ select = a then 1 else 0)) * f a := by
      rw [Finset.sum_comm]
      simp only [fadingExpectation, Finset.sum_mul]
    _ = _ := by
      exact Finset.sum_congr rfl fun a _ =>
        congrArg (fun w => w * f a) (fadingBondAssignment_probability p select a)

open Lean Elab Command in
run_cmd do
  for theoremName in [``fadingBondAssignment_probability, ``fadingBondExpectation_marginal] do
    let extra := (← Lean.collectAxioms theoremName).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{theoremName} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.ManhattanTorusWirelessCapacity
