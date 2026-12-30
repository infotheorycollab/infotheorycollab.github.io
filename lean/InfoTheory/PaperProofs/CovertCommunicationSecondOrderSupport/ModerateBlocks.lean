import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveAchievable

/-! Cut a finite product likelihood into independent blocks by interchanging the complementary coordinates of two copies. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_blocks (R : Fin n → ProbDist Z) (s : Finset (Fin n))
    (A B : Finset (Fin n → Z))
    (ha : ∀ x y : Fin n → Z, (∀ i ∈ s, x i = y i) → (x ∈ A ↔ y ∈ A))
    (hb : ∀ x y : Fin n → Z, (∀ i ∉ s, x i = y i) → (x ∈ B ↔ y ∈ B)) :
    let P := trueWordLaw R
    eventMass P (A ∩ B) = eventMass P A * eventMass P B := by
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
  have h (S : Finset X) : eventMass P S = ∑ x, if x ∈ S then P.pmf x else 0 := by
    rw [eventMass,← sum_filter,show univ.filter (fun x => x ∈ S) = S by ext; simp]
  rw [h,h,h,← mul_one (∑ x, if x ∈ A ∩ B then P.pmf x else 0),← P.sum_one,
    Fintype.sum_mul_sum,Fintype.sum_mul_sum,← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv e
  intro p
  have ha' : (e p).1 ∈ A ↔ p.1 ∈ A := ha _ _ fun i hi => ite_eq_left hi
  have hb' : (e p).2 ∈ B ↔ p.1 ∈ B := hb _ _ fun i hi => ite_eq_right hi
  simp only [mem_inter,ha',hb']
  by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.1 ∈ B <;> simp [h₁,h₂,he]

end
open Lean in
run_cmd do
  for decl in [``moderate_blocks] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
