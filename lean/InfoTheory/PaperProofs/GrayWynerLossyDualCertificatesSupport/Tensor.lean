import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.BlockSource
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Finset Set Bridge
namespace Product
variable {X : Type} [Fintype X] {n : ℕ}

def tensor (r : Fin n → X → ℝ) (x : Fin n → X) := ∏ i, r i (x i)

theorem mem {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X) :
    tensor r ∈ simplex (Fin n → X) := by
  refine ⟨fun x => prod_nonneg fun i _ => (hr i).1 (x i),?_⟩
  unfold tensor
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => (hr i).2

theorem expect {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X) (i : Fin n) (f : X → ℝ) :
    ∑ x, tensor r x * f (x i) = ∑ a, r i a * f a := by
  let F (j : Fin n) (x : X) := r j x * if j = i then f x else 1
  have hh (x : Fin n → X) : tensor r x * f (x i) = ∏ j, F j (x j) := by
    unfold F tensor
    rw [prod_mul_distrib]
    simp
  simp_rw [hh]
  rw [← Fintype.prod_sum F,← mul_prod_erase univ (fun j => ∑ x, F j x) (mem_univ i)]
  have hu : ∏ j ∈ univ.erase i, (∑ x, F j x) = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp only [F,if_neg (mem_erase.mp hj).1,mul_one]
    exact (hr j).2
  rw [hu,mul_one]
  simp [F]

theorem additive {r : Fin n → X → ℝ} (hr : ∀ i, r i ∈ simplex X)
    (f : Fin n → X → ℝ) :
    ∑ x, tensor r x * ∑ i, f i (x i) = ∑ i, ∑ a, r i a * f i a := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => expect hr i (f i)

end Product

open Lean in
run_cmd do
  for n in #[``Product.mem, ``Product.expect, ``Product.additive] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
