import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Components
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Numerator
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def weightMul (q d : Weight) : Weight :=
  ⟨q.val*d.val,mul_nonneg q.property.1 d.property.1,
    (mul_le_of_le_one_right q.property.1 d.property.2).trans q.property.2⟩

theorem refactor (q d : Weight) (hq : q.val < 1) {B : GroupPMF G} (A : GroupPMF G)
    (hb : B.HasFiniteEntropy) (hs : reflect B = B) :
    ∃ C : GroupPMF G, C.HasFiniteEntropy ∧ reflect C = C ∧
      spike q (mix d B A) = mix (weightMul q d) C A := by
  have h : 0 < 1-q.val*d.val :=
    sub_pos.mpr ((mul_le_of_le_one_right q.property.1 d.property.2).trans_lt hq)
  let v : Weight := ⟨q.val*(1-d.val)/(1-q.val*d.val),
    div_nonneg (mul_nonneg q.property.1 (sub_nonneg.mpr d.property.2)) h.le,
    (div_le_iff₀ h).mpr (by linarith)⟩
  refine ⟨spike v B,mix_finite v origin_finite hb,by rw [reflect_spike,hs],?_⟩
  apply GroupPMF.ext
  intro x
  simp only [v,weightMul,spike,mix]
  field_simp
  ring

open Lean in
run_cmd do
  for n in #[``weightMul, ``refactor] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
