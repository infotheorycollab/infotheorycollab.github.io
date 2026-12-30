import InfoTheory.PaperProofs.IsacMacPartialCribbingSupport.Channel
import InfoTheory.PaperProofs.GrayWynerLossyDualCertificatesSupport.Compression
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IsacMacPartialCribbing
open Real

open Finset Set
variable {A B X Y G H O D E : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [Fintype G] [Fintype H] [Fintype O]
namespace Channel
variable (C : Channel A B X Y G H O D E) (U : Cloud X Y)

/-- Retain the input law, both cribbing budgets and both individual cuts.
The conditional sum cut can only improve under this reduction. -/
def statistics (i : Fin U.n) : (X × Y) ⊕ Fin 4 → ℝ :=
  Sum.elim (U.atLabel i).pmf
    ![shannonEntropy ((U.x i).map C.g),shannonEntropy ((U.y i).map C.h),
      stateGain C.a C.b (U.atLabel i) C.W C.first,
      stateGain C.a C.b (U.atLabel i) C.W C.second]

def totalMass : ((X × Y) ⊕ Fin 4 → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ x : X × Y, f (.inl x)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' t f := by simp [mul_sum]

theorem support :
    ∃ V : Cloud X Y, V.n ≤ Fintype.card X * Fintype.card Y + 4 ∧
      V.law = U.law ∧ C.budget₁ V = C.budget₁ U ∧ C.budget₂ V = C.budget₂ U ∧
      C.cut V C.first = C.cut U C.first ∧ C.cut V C.second = C.cut U C.second ∧
      C.cut U C.tag ≤ C.cut V C.tag := by
  let cost := fun i => -stateGain C.a C.b (U.atLabel i) C.W C.tag
  obtain ⟨n,hn,w,f,hw,he,hc⟩ :=
    GrayWynerLossyDualCertificates.Support.compress (C.statistics U) cost U.w.pmf
      totalMass (fun i => (U.atLabel i).sum_one) ⟨U.w.nonneg,U.w.sum_one⟩
  let V : Cloud X Y := ⟨n,⟨w,hw.1,hw.2⟩,U.x ∘ f,U.y ∘ f⟩
  have h (j : (X × Y) ⊕ Fin 4) :
      (∑ i, w i * C.statistics U (f i) j) =
        ∑ i, U.w.pmf i * C.statistics U i j := by
    simpa [Finset.sum_apply] using congrFun he j
  refine ⟨V,by simpa [V,Fintype.card_prod] using hn,?_,h (.inr 0),h (.inr 1),
    h (.inr 2),h (.inr 3),?_⟩
  · have hf : V.law.pmf = U.law.pmf := funext fun x => h (.inl x)
    exact (by generalize V.law = a at *; generalize U.law = b at *; cases a; cases b; simp_all)
  · simp only [cost,mul_neg,sum_neg_distrib,neg_le_neg_iff] at hc
    exact hc
end Channel
open Lean in
run_cmd do
  for n in #[``Channel.statistics, ``Channel.totalMass, ``Channel.support] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IsacMacPartialCribbing
end
