import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Selector
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

def mean (t : Weight) (a b : ℝ) := (1-t.val)*a+t.val*b

theorem mean_add (t : Weight) (a b c d : ℝ) :
    mean t (a+b) (c+d) = mean t a c + mean t b d := by unfold mean; ring

theorem mean_mem (t : Weight) {a b c : ℝ} (ha : a ∈ Set.Icc 0 c)
    (hb : b ∈ Set.Icc 0 c) : mean t a b ∈ Set.Icc 0 c := by
  have ht := sub_nonneg.mpr t.property.2
  refine ⟨add_nonneg (mul_nonneg ht ha.1) (mul_nonneg t.property.1 hb.1), ?_⟩
  refine (add_le_add (mul_le_mul_of_nonneg_left ha.2 ht)
    (mul_le_mul_of_nonneg_left hb.2 t.property.1)).trans ?_
  exact le_of_eq (by ring)

theorem entropy_info (t : Weight) (P Q : GroupPMF α) :
    (mix t P Q).entropy = mean t P.entropy Q.entropy + info t P Q := by
  unfold mean info
  ring

theorem two_labels (t : Weight) {A B C D : GroupPMF G}
    (ha : A.HasFiniteEntropy) (hb : B.HasFiniteEntropy)
    (hc : C.HasFiniteEntropy) (hd : D.HasFiniteEntropy) :
    ∃ e ∈ Set.Icc (-binEnt t.val) (2*binEnt t.val),
      ((mix t A B).conv (mix t C D)).entropy - (mix t A B).entropy =
      mean t (mean t (A.conv C).entropy (A.conv D).entropy)
        (mean t (B.conv C).entropy (B.conv D).entropy) -
      mean t A.entropy B.entropy + e := by
  have hm := mean_mem t
    (info_bounds t (hasFiniteEntropy_conv A C ha hc) (hasFiniteEntropy_conv A D ha hd))
    (info_bounds t (hasFiniteEntropy_conv B C hb hc) (hasFiniteEntropy_conv B D hb hd))
  have ho := info_bounds t
    (mix_finite t (hasFiniteEntropy_conv A C ha hc) (hasFiniteEntropy_conv A D ha hd))
    (mix_finite t (hasFiniteEntropy_conv B C hb hc) (hasFiniteEntropy_conv B D hb hd))
  have hi := info_bounds t ha hb
  refine ⟨mean t (info t (A.conv C) (A.conv D)) (info t (B.conv C) (B.conv D)) +
    info t (mix t (A.conv C) (A.conv D)) (mix t (B.conv C) (B.conv D)) - info t A B, ?_, ?_⟩
  · constructor <;> linarith only [hm.1,hm.2,ho.1,ho.2,hi.1,hi.2]
  rw [mix_conv,conv_mix,conv_mix,entropy_info,entropy_info t A B,
    entropy_info t (A.conv C),entropy_info t (B.conv C),mean_add]
  ring

open Lean in
run_cmd do
  for n in #[``mean, ``mean_add, ``mean_mem, ``entropy_info, ``two_labels] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
