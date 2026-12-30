import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.CostMatrix
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset
namespace Thinning
variable {A B C D R S : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype R] [Fintype S]

theorem avg_pair [Nonempty B] (u : R ≃ A × B) (f : A → ℝ) :
    avg univ (fun x => f (u x).1) = avg univ f := by
  have he := Equiv.sum_comp u (fun p => f p.1)
  simp only [avg,card_univ,Fintype.card_congr u,Fintype.card_prod,Nat.cast_mul]
  rw [he,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  have hb : (Fintype.card B:ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_div_div,div_right_comm,mul_div_cancel_left₀ _ hb]

theorem matrix_pair [Nonempty B] [Nonempty D] (u : R ≃ A × B) (v : S ≃ C × D)
    (f : A → C → ℝ) :
    matrix (fun x y => f (u x).1 (v y).1) = matrix f := by
  unfold matrix
  have h (a) := avg_pair v (f a)
  simp_rw [h]
  exact avg_pair u (fun a => avg univ (f a))

theorem combine [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (u : R ≃ A × B) (v : S ≃ C × D) (f : A → C → ℝ) (g : B → D → ℝ)
    (r s d : ℝ) :
    matrix (fun x y => (r*f (u x).1 (v y).1+s*g (u x).2 (v y).2)/d) =
      (r*matrix f+s*matrix g)/d := by
  rw [← matrix_pair u v f,← matrix_pair (u.trans (Equiv.prodComm _ _))
    (v.trans (Equiv.prodComm _ _)) g]
  simp only [matrix,avg,Equiv.trans_apply,Equiv.prodComm_apply,Prod.fst_swap,
    ← sum_div,sum_add_distrib,← mul_sum]
  ring
end Thinning
open Lean in
run_cmd do
  for n in #[``Thinning.avg_pair, ``Thinning.matrix_pair, ``Thinning.combine] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
