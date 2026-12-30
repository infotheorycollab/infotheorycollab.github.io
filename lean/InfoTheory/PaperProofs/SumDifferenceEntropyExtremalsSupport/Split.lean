import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Normalize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def asym (R : GroupPMF G) : Weight :=
  ⟨R.tvDist (reflect R),tvDist_nonneg _ _,tvDist_le_one _ _⟩

theorem split_law (R : GroupPMF G) :
    ∃ B A : GroupPMF G, reflect B = B ∧ R = mix (asym R) B A := by
  let Q := reflect R
  let f := fun x => min (R.pmf x) (Q.pmf x)
  have hP : HasSum R.pmf 1 := R.tsum_one ▸ R.summable.hasSum
  have hQ : HasSum Q.pmf 1 := Q.tsum_one ▸ Q.summable.hasSum
  have hf : HasSum f (1-(asym R).val) := by
    have h := ((hP.add hQ).sub (summable_abs_sub R Q).hasSum).mul_left (1/2)
    change HasSum f (1 - 1/2 * ∑' x, |R.pmf x - Q.pmf x|)
    convert h using 1
    · funext x
      simp only [f,min_def]
      split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
    · ring
  have hg : HasSum (fun x => R.pmf x - f x) (asym R).val := by
    have hh := hP.sub hf
    rw [sub_sub_cancel] at hh
    exact hh
  obtain ⟨B,hb,hs⟩ := normalize (fun x => le_min (R.nonneg x) (Q.nonneg x)) hf
  obtain ⟨A,ha,_⟩ := normalize (fun x => sub_nonneg.mpr (min_le_left _ _)) hg
  refine ⟨B,A,hs (fun x => by simp [f,Q,reflect,min_comm]),?_⟩
  apply GroupPMF.ext
  intro x
  simp only [mix,hb,ha]
  ring

open Lean in
run_cmd do
  for n in #[``asym, ``split_law] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
