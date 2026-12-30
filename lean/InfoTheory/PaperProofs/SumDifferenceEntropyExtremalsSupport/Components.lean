import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Split
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Blocks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def complement (t : Weight) : Weight :=
  ⟨1-t.val,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩

theorem swap_mix (t : Weight) (A B : GroupPMF α) : mix t A B = mix (complement t) B A := by
  apply GroupPMF.ext
  intro x
  simp only [mix,complement]
  ring

theorem finite_split {R : GroupPMF G} (hr : R.HasFiniteEntropy) (hd : 0 < (asym R).val) :
    ∃ B A : GroupPMF G, B.HasFiniteEntropy ∧ A.HasFiniteEntropy ∧
      reflect B = B ∧ R = mix (asym R) B A := by
  obtain ⟨B,A,hs,h⟩ := split_law R
  have hm : (mix (asym R) B A).HasFiniteEntropy := by rw [← h]; exact hr
  have ha := finite_component _ hd hm
  rcases (asym R).property.2.eq_or_lt with he|he
  · refine ⟨dirac 0,A,origin_finite,ha,reflect_origin,h.trans ?_⟩
    apply GroupPMF.ext
    intro x
    simp [mix,he]
  rw [swap_mix] at hm
  exact ⟨B,A,finite_component _ (sub_pos.mpr he) hm,ha,hs,h⟩

theorem symmetric_of_zero {R : GroupPMF G} (hd : (asym R).val = 0) :
    reflect R = R := by
  obtain ⟨B,A,hs,h⟩ := split_law R
  have he : R = B := by
    refine h.trans ?_
    apply GroupPMF.ext
    intro x
    simp [mix,hd]
  rw [he,hs]

open Lean in
run_cmd do
  for n in #[``complement, ``swap_mix, ``finite_split, ``symmetric_of_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
