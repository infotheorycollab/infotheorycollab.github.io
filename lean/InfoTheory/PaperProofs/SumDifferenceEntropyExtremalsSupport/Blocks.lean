import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Product
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Uniform
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.TwoLabels
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

variable {H : Type} [AddCommGroup H] [Fintype G]

def block (t : Weight) (V : GroupPMF G) (T : GroupPMF H) :=
  mix t ((uniform G).prod (dirac 0)) (V.prod T)

def cross (V : GroupPMF G) (T : GroupPMF H) :=
  log (Fintype.card G) - V.entropy + T.entropy

theorem cross_nonneg (V : GroupPMF G) (T : GroupPMF H) : 0 ≤ cross V T :=
  add_nonneg (sub_nonneg.mpr (finite_entropy_le V)) T.entropy_nonneg

theorem block_entropy (t : Weight) (V W : GroupPMF G) {T S : GroupPMF H}
    (ht : T.HasFiniteEntropy) (hs : S.HasFiniteEntropy) (he : S.entropy = T.entropy) :
    ∃ e ∈ Set.Icc (-binEnt t.val) (2*binEnt t.val),
      ((block t V T).conv (block t W S)).entropy - (block t V T).entropy =
      t.val*(1-t.val)*cross V T +
      t.val^2*((V.conv W).entropy - V.entropy + ((T.conv S).entropy - T.entropy)) + e := by
  have hu := finite_law (uniform G)
  have ho : (dirac (0:H)).HasFiniteEntropy := origin_finite
  have ha := (prod_entropy hu ho).1
  obtain ⟨e,he',h⟩ := two_labels t ha (prod_entropy (finite_law V) ht).1 ha
    (prod_entropy (finite_law W) hs).1
  refine ⟨e,he',h.trans ?_⟩
  rw [prod_conv,prod_conv,prod_conv,prod_conv,conv_comm (uniform G) W,
    absorb,absorb,absorb,dirac_zero_conv,dirac_zero_conv,conv_dirac_zero,
    (prod_entropy hu ho).2, (prod_entropy hu hs).2,(prod_entropy hu ht).2,
    (prod_entropy (finite_law (V.conv W)) (hasFiniteEntropy_conv T S ht hs)).2,
    (prod_entropy (finite_law V) ht).2, origin_entropy,uniform_entropy,he]
  unfold mean cross
  ring

omit [Fintype G] in
theorem reflect_mix (t : Weight) (P Q : GroupPMF G) :
    reflect (mix t P Q) = mix t (reflect P) (reflect Q) := by
  apply GroupPMF.ext
  intro x
  rfl

theorem reflect_block (t : Weight) (V : GroupPMF G) (T : GroupPMF H) :
    reflect (block t V T) = block t (reflect V) (reflect T) := by
  unfold block
  rw [reflect_mix,reflect_prod,reflect_prod,reflect_uniform,reflect_origin]

open Lean in
run_cmd do
  for n in #[``block, ``cross, ``cross_nonneg, ``block_entropy, ``reflect_mix, ``reflect_block] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
