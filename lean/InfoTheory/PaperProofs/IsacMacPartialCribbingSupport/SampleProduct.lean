import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Family
import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.RecordLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Bridge Known.Operational
open scoped Classical
namespace Packing
variable {A B : Type} [Fintype A] [Fintype B] {m : ℕ}

theorem zip_mean (P : Fin m → ProbDist A) (W : Fin m → A → ProbDist B)
    (F : (Fin m → A × B) → ℝ) :
    mean (piProdDist (fun i => join (P i) (W i))) F =
      mean (piProdDist P) (fun x => mean (piProdDist (fun i => W i (x i)))
        (fun y => F (fun i => (x i,y i)))) := by
  rw [mean,sum_tuple_pair_split]
  simp only [mean,piProdDist,join,prod_mul_distrib,mul_sum,mul_assoc]

theorem push_pi (P : Fin m → ProbDist A) (f : Fin m → A → B) :
    (piProdDist P).map (fun x i => f i (x i)) = piProdDist (fun i => (P i).map (f i)) := by
  apply probDist_eq_of_pmf
  intro y
  let F := fun i a => if f i a = y i then (P i).pmf a else 0
  trans ∑ x : Fin m → A, ∏ i, F i (x i)
  · refine sum_congr rfl fun x _ => ?_
    unfold F
    rw [Fintype.prod_ite_zero]
    by_cases h : (fun i => f i (x i)) = y
    · have hh : ∀ i, f i (x i) = y i := fun i => congrFun h i
      simp [h,hh,piProdDist]
    · have hh : ¬∀ i, f i (x i) = y i := fun e => h (funext e)
      simp only [ite_eq_right h,ite_eq_right hh]
  · rw [← Fintype.prod_sum F]
    refine prod_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    unfold F
    split <;> simp_all [ProbDist.map]

theorem law_of_mean (P : ProbDist A) (Q : ProbDist B) (f : A → B)
    (h : ∀ F : B → ℝ, mean P (fun a => F (f a)) = mean Q F) :
    P.map f = Q := by
  apply probDist_eq_of_pmf
  intro y
  have he := (project_mean P f (fun z => if z = y then 1 else 0)).trans
    (h (fun z => if z = y then 1 else 0))
  simpa [mean,mul_ite] using he
end Packing
open Lean in
run_cmd do
  for n in #[``Packing.zip_mean, ``Packing.push_pi, ``Packing.law_of_mean] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
