import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TailLaw
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

/-- Mutual information of a Bernoulli selector with its output,
written as output entropy minus conditional output entropy. -/
def info (t : Weight) (P Q : GroupPMF α) :=
  (mix t P Q).entropy - ((1-t.val)*P.entropy + t.val*Q.entropy)

theorem info_bounds (t : Weight) {P Q : GroupPMF α} (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) : info t P Q ∈ Set.Icc 0 (binEnt t.val) :=
  ⟨sub_nonneg.mpr (entropy_mix_ge t hp hq),
    sub_le_iff_le_add'.mpr (entropy_mix_le t hp hq)⟩

/-- Selector is the event that both independent samples land in the tail. -/
def errorTerm (q : Weight) (P Q : GroupPMF G) :=
  info (both q) (spike (single q) (mix half P Q)) (P.conv Q)

theorem error_bounds (q : Weight) {P Q : GroupPMF G} (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) : errorTerm q P Q ∈ Set.Icc 0 (binEnt (q.val^2)) :=
  info_bounds (both q) (mix_finite (single q) origin_finite (mix_finite half hp hq))
    (hasFiniteEntropy_conv P Q hp hq)

theorem tail_entropy (q : Weight) {P Q : GroupPMF G} (hp : P.HasFiniteEntropy)
    (hq : Q.HasFiniteEntropy) (p0 : P.pmf 0 = 0) (q0 : Q.pmf 0 = 0) :
    ((spike q P).conv (spike q Q)).entropy =
      2*q.val*(1-q.val)*(mix half P Q).entropy + (1-q.val^2)*binEnt (single q).val +
      q.val^2*(P.conv Q).entropy + errorTerm q P Q := by
  have z : (mix half P Q).pmf 0 = 0 := by simp [mix,p0,q0]
  have w : (1-q.val^2)*(single q).val = 2*q.val*(1-q.val) := by
    have h : 0 < 1+q.val := by linarith [q.property.1]
    simp only [single]
    field_simp
    ring
  rw [tail_law,errorTerm,info,spike_entropy _ (mix_finite half hp hq) z,← w]
  simp only [both]
  ring

open Lean in
run_cmd do
  for n in #[``info, ``info_bounds, ``errorTerm, ``error_bounds, ``tail_entropy] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
