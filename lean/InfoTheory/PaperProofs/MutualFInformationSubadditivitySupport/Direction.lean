import Mathlib.LinearAlgebra.Dimension.Finite
import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Test
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X : Type} [Fintype X]

theorem direction (hx : 4 < Fintype.card X) (A B j : X → ℝ) :
    ∃ z : X → ℝ, (∑ x, z x) = 0 ∧ (∑ x, z x*A x) = 0 ∧ (∑ x, z x*B x) = 0 ∧
      (∑ x, z x*(A x*B x)) = 0 ∧ 0 ≤ (∑ x, z x*j x) ∧ ∃ i, z i < 0 := by
  let v : X → Fin 4 → ℝ := fun x => ![1,A x,B x,A x*B x]
  have hn : ¬ LinearIndependent ℝ v := by
    intro h
    have := h.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨w,hw,idx,hidx⟩ := Fintype.not_linearIndependent_iff.mp hn
  obtain ⟨z,hz,a,ha,hj⟩ : ∃ z : X → ℝ, (∑ x, z x • v x) = 0 ∧
      ∃ a, z a ≠ 0 ∧ 0 ≤ (∑ x, z x*j x) := by
    rcases le_total 0 (∑ x, w x*j x) with h|h
    · exact ⟨w,hw,idx,hidx,h⟩
    · exact ⟨fun x => -w x,by simp [neg_smul,Finset.sum_neg_distrib,hw],
        idx,neg_ne_zero.mpr hidx,by simpa [neg_mul,Finset.sum_neg_distrib]⟩
  have e (i : Fin 4) := congrFun hz i
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at e
  have h₀ : (∑ x, z x) = 0 := by simpa [v] using e 0
  refine ⟨z,h₀,by simpa [v] using e 1,by simpa [v] using e 2,by simpa [v] using e 3,hj,?_⟩
  by_contra! h
  exact ha ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).mp h₀ a (Finset.mem_univ _))

theorem move (p : Law X) (z : X → ℝ) (h : ∃ i, z i < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ (∀ i, 0 ≤ p.w i+t*z i) ∧ ∃ i, p.w i+t*z i = 0 := by
  let S := Finset.univ.filter fun i => z i < 0
  obtain ⟨i,hi⟩ := h
  have hs : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  obtain ⟨x,hx,ht⟩ := S.exists_min_image (fun i => p.w i/(-z i)) hs
  have hz := (Finset.mem_filter.mp hx).2
  have hp : 0 ≤ p.w x/(-z x) := div_nonneg (p.nn x) (by linarith)
  refine ⟨_,hp,?_,x,?_⟩
  · intro y
    rcases lt_or_ge (z y) 0 with he|he
    · have hh := (le_div_iff₀ (neg_pos.mpr he)).mp (ht y (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,he⟩))
      linarith
    · exact add_nonneg (p.nn y) (mul_nonneg hp he)
  · have h' := div_mul_cancel₀ (p.w x) (neg_pos.mpr hz).ne'
    linarith

open Lean in
run_cmd do
  for n in #[``direction, ``move] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
