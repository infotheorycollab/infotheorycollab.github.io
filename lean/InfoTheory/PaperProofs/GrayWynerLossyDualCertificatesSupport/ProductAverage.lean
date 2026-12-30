import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.IndexedSplit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
open Real

open Set Finset
namespace Product
variable {n : ℕ} {X : Type} [Fintype X] {p : Fin n → X → ℝ}

theorem coordinate (s : ∀ i, Split (p i)) (i : Fin n) (f : ∀ j, Fin (s j).n → ℝ) :
    ∑ u : ∀ j, Fin (s j).n, (∏ j, (s j).w (u j))*f i (u i) =
      ∑ a, (s i).w a * f i a := by
  let F := fun j x => (s j).w x * if j = i then f j x else 1
  have hh (u : ∀ j, Fin (s j).n) :
      (∏ j, (s j).w (u j))*f i (u i) = ∏ j, F j (u j) := by
    unfold F
    rw [prod_mul_distrib]
    simp
  simp_rw [hh]
  rw [← Fintype.prod_sum F,← mul_prod_erase univ (fun j => ∑ x, F j x) (mem_univ i)]
  have hu : ∏ j ∈ univ.erase i, (∑ x, F j x) = 1 := by
    refine prod_eq_one fun j hj => ?_
    simp only [F,if_neg (mem_erase.mp hj).1,mul_one]
    exact (s j).weights.2
  rw [hu,mul_one]
  simp [F]

theorem compare (s : ∀ i, Split (p i)) (f : Functional (Fin n → X))
    (g : Fin n → Functional X)
    (h : ∀ r : Fin n → X → ℝ, (∀ i, r i ∈ simplex X) → f (tensor r) ≤ ∑ i, g i (r i)) :
    ∃ t : Split (tensor p), t.avg f ≤ ∑ i, (s i).avg (g i) := by
  obtain ⟨t,ht⟩ := splits s
  refine ⟨t,?_⟩
  rw [ht]
  have hh (u : ∀ j, Fin (s j).n) := mul_le_mul_of_nonneg_left
    (h (fun i => (s i).r (u i)) (fun i => (s i).rows _))
    (show 0 ≤ ∏ j, (s j).w (u j) from prod_nonneg fun j _ => (s j).weights.1 _)
  apply le_trans (sum_le_sum fun u _ => hh u)
  simp only [mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i _ => coordinate s i (fun j a => g j ((s j).r a)))

end Product

open Lean in
run_cmd do
  for n in #[``Product.coordinate, ``Product.compare] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.GrayWynerLossyDualCertificates
end
