import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Translate
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Normalize
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- The maximum is attained at an atom of mass 1-q. -/
def AtMass (q : Weight) (P : GroupPMF G) : Prop :=
  P.HasFiniteEntropy ∧ (∃ a, P.pmf a = 1-q.val) ∧ ∀ x, P.pmf x ≤ 1-q.val

theorem center (q : Weight) (hq : 0 < q.val) {P : GroupPMF G}
    (hp : P.HasFiniteEntropy) (hz : P.pmf 0 = 1-q.val) :
    ∃ R : GroupPMF G, R.HasFiniteEntropy ∧ R.pmf 0 = 0 ∧ P = spike q R := by
  let f := fun x => P.pmf x - (1-q.val)*(dirac 0).pmf x
  have hf (x : G) : 0 ≤ f x := by
    by_cases h : x = 0
    · simp [f,dirac,h,hz]
    simp [f,dirac,h,P.nonneg]
  have hP : HasSum P.pmf 1 := P.tsum_one ▸ P.summable.hasSum
  have hD : HasSum (dirac (0:G)).pmf 1 := (dirac (0:G)).tsum_one ▸
    (dirac (0:G)).summable.hasSum
  have hh : HasSum f q.val := by
    have h := hP.sub (hD.mul_left (1-q.val))
    rw [mul_one,sub_sub_cancel] at h
    exact h
  obtain ⟨R,he,_⟩ := normalize hf hh
  have hm : P = mix q (dirac 0) R := by
    apply GroupPMF.ext
    intro x
    simp only [mix,he,f]
    ring
  have hr := finite_component q hq (show (mix q (dirac 0) R).HasFiniteEntropy by
    rw [← hm]; exact hp)
  refine ⟨R,hr,?_,hm⟩
  have h := he 0
  simp [f,dirac,hz,hq.ne'] at h
  exact h

open Lean in
run_cmd do
  for n in #[``AtMass, ``center] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
