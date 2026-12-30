import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TypeOrbit
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory InfoTheory.Bridge
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {n : ℕ}

theorem empirical_sum (hn : 0 < n) (x : Fin n → α) (f : α → ℝ) :
    ∑ a, (empiricalType hn x).pmf a * f a = (∑ i, f (x i)) / n := by
  have he (a : α) : (empiricalType hn x).pmf a * f a =
      (∑ i, if x i = a then f a else 0) / n := by
    change (typeCount x a:ℝ) / n * f a = _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,div_mul_eq_mul_div]
    unfold typeCount
    congr
  simp_rw [he]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp

theorem empirical_map (hn : 0 < n) (x : Fin n → α) (f : α → β) :
    (empiricalType hn x).map f = empiricalType hn (f ∘ x) := by
  apply dist_ext
  funext b
  have h := empirical_sum hn x (fun a => if f a = b then 1 else 0)
  have h' := empirical_sum hn (f ∘ x) (fun a => if a = b then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Function.comp_apply,Finset.sum_ite_eq',
    Finset.mem_univ,if_true] at h h'
  exact h.trans h'.symm

theorem map_marginals (W : ProbDist (α × β)) :
    W.map Prod.fst = W.fst ∧ W.map Prod.snd = W.snd := by
  constructor
  · apply dist_ext
    funext a
    simp only [ProbDist.map,ProbDist.fst,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp
  apply dist_ext
  funext b
  simp [ProbDist.map,ProbDist.snd,Fintype.sum_prod_type]

open Lean in
run_cmd do
  for n in #[``empirical_sum, ``empirical_map, ``map_marginals] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
