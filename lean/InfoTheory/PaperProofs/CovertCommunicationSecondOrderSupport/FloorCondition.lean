import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorBounded

/-! Detection-floor converse. Conditioning on the active outputs by swapping the inactive coordinates of two independent product observations. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_condition (R : Fin n → ProbDist Z) (s : Finset (Fin n))
    (A : Finset (Fin n → Z)) (u : Z → ℝ) (t : ℝ)
    (ha : ∀ x y : Fin n → Z, (∀ i ∈ s, x i = y i) → (x ∈ A ↔ y ∈ A)) :
    let P := trueWordLaw R
    eventMass P (A ∩ univ.filter fun z => (∑ i, u (z i)) ≤ t) =
      ∑ x ∈ A, P.pmf x * eventMass P
        (univ.filter fun y => (∑ i ∈ sᶜ, u (y i)) ≤ t - ∑ i ∈ s, u (x i)) := by
  intro P
  let X := Fin n → Z
  let f : X × X → X × X := fun p =>
    (fun i => if i ∈ s then p.1 i else p.2 i,
     fun i => if i ∈ s then p.2 i else p.1 i)
  have hf : Function.Involutive f := by
    intro p
    apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [f,h]
  let e := hf.toPerm
  have he (p : X × X) : P.pmf (e p).1 * P.pmf (e p).2 = P.pmf p.1 * P.pmf p.2 := by
    change (∏ i, (R i).pmf ((f p).1 i)) * (∏ i, (R i).pmf ((f p).2 i)) =
      (∏ i, (R i).pmf (p.1 i)) * ∏ i, (R i).pmf (p.2 i)
    rw [← prod_mul_distrib,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> simp [f,h,mul_comm]
  let G := univ.filter fun z : X => (∑ i, u (z i)) ≤ t
  have h (S : Finset X) (g : X → ℝ) :
      ∑ x ∈ S, g x = ∑ x, if x ∈ S then g x else 0 := by
    rw [← sum_filter,show univ.filter (fun x => x ∈ S) = S by ext; simp]
  rw [eventMass,h (A ∩ G),← mul_one (∑ x, if x ∈ A ∩ G then P.pmf x else 0),
    ← P.sum_one,Fintype.sum_mul_sum,h A,← Fintype.sum_prod_type']
  simp only [eventMass,sum_filter,mul_sum,ite_sum_zero,← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro p
  have ha' : (e p).1 ∈ A ↔ p.1 ∈ A := ha _ _ fun i hi => ite_eq_left hi
  have h1 : (∑ i ∈ s, u ((e p).1 i)) = ∑ i ∈ s, u (p.1 i) :=
    sum_congr rfl fun i hi => congrArg u (ite_eq_left hi)
  have h2 : (∑ i ∈ sᶜ, u ((e p).2 i)) = ∑ i ∈ sᶜ, u (p.1 i) :=
    sum_congr rfl fun i hi => congrArg u (ite_eq_right (mem_compl.mp hi))
  have hh : ((∑ i ∈ sᶜ, u (p.1 i)) ≤ t - ∑ i ∈ s, u (p.1 i)) ↔ p.1 ∈ G := by
    rw [le_sub_iff_add_le',sum_add_sum_compl]
    simp [G]
  simp only [mem_inter,ha',h1,h2,hh]
  by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.1 ∈ G <;> simp [h₁,h₂,he]

end
open Lean in
run_cmd do
  for decl in [``floor_condition] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
