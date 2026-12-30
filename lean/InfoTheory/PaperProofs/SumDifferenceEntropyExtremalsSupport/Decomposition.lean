import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Selector
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def plus (P : GroupPMF G) := (P.conv P).entropy - P.entropy
def minus (P : GroupPMF G) := (P.conv (reflect P)).entropy - P.entropy
def J (P : GroupPMF G) := (mix half P (reflect P)).entropy - P.entropy
def F (q : Weight) := (1-q.val^2)*binEnt (single q).val - binEnt q.val

theorem mix_self (t : Weight) (P : GroupPMF α) : mix t P P = P := by
  apply GroupPMF.ext
  intro x
  simp only [mix]
  ring

/-- Exact tail-count identities and both selector bounds, including endpoint weights. -/
theorem tail_decomposition (q : Weight) {R : GroupPMF G} (hr : R.HasFiniteEntropy)
    (hz : R.pmf 0 = 0) :
    minus (spike q R) =
      q.val*(1-q.val)*R.entropy + q.val^2*minus R + 2*q.val*(1-q.val)*J R + F q +
        errorTerm q R (reflect R) ∧
    minus (spike q R) - plus (spike q R) =
      2*q.val*(1-q.val)*J R + q.val^2*(minus R - plus R) + errorTerm q R (reflect R) -
        errorTerm q R R ∧
    errorTerm q R (reflect R) ∈ Set.Icc 0 (binEnt (q.val^2)) ∧
    errorTerm q R R ∈ Set.Icc 0 (binEnt (q.val^2)) := by
  have hn := reflect_finite hr
  have hnz : (reflect R).pmf 0 = 0 := by simp [reflect,hz]
  refine ⟨?_,?_,error_bounds q hr hn,error_bounds q hr hr⟩
  · unfold minus J F
    rw [reflect_spike,tail_entropy q hr hn hz hnz,spike_entropy q hr hz]
    ring
  · unfold minus plus J
    rw [reflect_spike,tail_entropy q hr hn hz hnz,tail_entropy q hr hr hz hz,mix_self]
    ring

open Lean in
run_cmd do
  for n in #[``plus, ``minus, ``J, ``F, ``mix_self, ``tail_decomposition] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
