import InfoTheory.PaperProofs.NetworkCodingAdderRelativizationSupport.Score
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingAdderRelativization
open Finset

open scoped Classical
open Real
variable {α β : Type} [Fintype α] [Fintype β]
variable {t : ℕ} {γ : ℝ}

theorem collision_cost (hγ : 0 ≤ γ) (w : Book t α β) (x u : α) (y v : β)
    (h : addWord (first w x) (second w y) = addWord (first w u) (second w v)) :
    1 ≤ tailCost γ w x y ∨ 1 ≤ costAB γ w x y u v := by
  let s (i : Fin t) := signBit ((w i).1 x) ((w i).2 y)
  by_cases he : 2*γ*t ≤ ∑ i, s i
  · left
    unfold tailCost tailFactor
    rw [← Real.exp_sum,Real.one_le_exp_iff,sum_sub_distrib,← mul_sum,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 0 ≤ 2*γ*(∑ i, s i) - t*(4*γ^2)
    linarith only [mul_le_mul_of_nonneg_left he hγ]
  right
  have hf : costAB γ w x y u v = ∏ i, (2:ℝ)^(γ-s i/2) := by
    apply prod_congr rfl
    intro i _
    exact if_pos (congrFun h i)
  rw [hf,← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
  apply Real.one_le_rpow (by norm_num)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [div_eq_mul_inv,← sum_mul]
  linarith only [he]

theorem score_lower (γ : ℝ) (w : Book t α β) (x : α) (y : β) :
    tailCost γ w x y ≤ score γ w (x,y) ∧
    (∀ u, u ≠ x → costA w x u ≤ score γ w (x,y)) ∧
    (∀ v, v ≠ y → costB w y v ≤ score γ w (x,y)) ∧
    ∀ u v, u ≠ x → v ≠ y → costAB γ w x y u v ≤ score γ w (x,y) := by
  have ht := tail_nonneg γ w x y
  have ha := sum_nonneg (s := univ.erase x) (fun u _ => costA_nonneg w x u)
  have hb := sum_nonneg (s := univ.erase y) (fun v _ => costB_nonneg w y v)
  have hd (u : α) := sum_nonneg (s := univ.erase y) (fun v _ => costAB_nonneg γ w x y u v)
  have hc := sum_nonneg (s := univ.erase x) (fun u _ => hd u)
  simp only [score]
  refine ⟨by linarith,?_,?_,?_⟩
  · intro u hu
    apply le_trans (single_le_sum (fun j _ => costA_nonneg w x j) (mem_erase.mpr ⟨hu,mem_univ u⟩))
    linarith
  · intro v hv
    apply le_trans (single_le_sum (fun j _ => costB_nonneg w y j) (mem_erase.mpr ⟨hv,mem_univ v⟩))
    linarith
  intro u v hu hv
  apply le_trans (single_le_sum (fun j _ => costAB_nonneg γ w x y u j) (mem_erase.mpr ⟨hv,mem_univ v⟩))
  apply le_trans (single_le_sum (fun j _ => hd j) (mem_erase.mpr ⟨hu,mem_univ u⟩))
  linarith

open Lean in
run_cmd do
  for n in #[``collision_cost, ``score_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingAdderRelativization
end
