import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Mixture
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem weighted_sum {P : GroupPMF α} (hp : P.HasFiniteEntropy) {a : ℝ} (ha : 0 ≤ a) :
    HasSum (fun x => entTerm (a*P.pmf x)) (entTerm a + a*P.entropy) := by
  have h := (P.summable.hasSum.mul_right (entTerm a)).add (hp.hasSum.mul_left a)
  rw [P.tsum_one,one_mul] at h
  simp_rw [fun x => ent_mul ha (P.nonneg x)]
  exact h

variable (t : Weight) {P Q : GroupPMF α} (hp : P.HasFiniteEntropy) (hq : Q.HasFiniteEntropy)
include hp hq

theorem mix_finite : (mix t P Q).HasFiniteEntropy := by
  apply Summable.of_nonneg_of_le (fun x => entTerm_nonneg
    ((mix t P Q).nonneg x) ((mix t P Q).le_one x)) _
    ((weighted_sum hp (sub_nonneg.mpr t.property.2)).add (weighted_sum hq t.property.1)).summable
  intro x
  exact ent_add_le (mul_nonneg (sub_nonneg.mpr t.property.2) (P.nonneg x))
    (mul_nonneg t.property.1 (Q.nonneg x))

theorem entropy_mix_le :
    (mix t P Q).entropy ≤ (1-t.val)*P.entropy + t.val*Q.entropy + binEnt t.val := by
  have h := (weighted_sum hp (sub_nonneg.mpr t.property.2)).add (weighted_sum hq t.property.1)
  apply le_trans (b := (entTerm (1-t.val)+(1-t.val)*P.entropy)+(entTerm t.val+t.val*Q.entropy))
  · apply hasSum_le _ (mix_finite t hp hq).hasSum h
    exact fun x => ent_add_le (mul_nonneg (sub_nonneg.mpr t.property.2) (P.nonneg x))
      (mul_nonneg t.property.1 (Q.nonneg x))
  unfold binEnt
  exact le_of_eq (by ring)

theorem entropy_mix_ge :
    (1-t.val)*P.entropy + t.val*Q.entropy ≤ (mix t P Q).entropy :=
  hasSum_le (ent_mix t P Q)
    ((hp.hasSum.mul_left (1-t.val)).add (hq.hasSum.mul_left t.val))
    (mix_finite t hp hq).hasSum

theorem entropy_disjoint (h : ∀ x, P.pmf x = 0 ∨ Q.pmf x = 0) :
    (mix t P Q).entropy = (1-t.val)*P.entropy + t.val*Q.entropy + binEnt t.val := by
  have hs := (weighted_sum hp (sub_nonneg.mpr t.property.2)).add (weighted_sum hq t.property.1)
  have he (x) : entTerm ((mix t P Q).pmf x) =
      entTerm ((1-t.val)*P.pmf x) + entTerm (t.val*Q.pmf x) := by
    rcases h x with hx|hx <;> simp [mix,hx,entTerm_zero]
  unfold entropy
  simp_rw [he]
  rw [hs.tsum_eq]
  unfold binEnt entropy
  ring
open Lean in
run_cmd do
  for n in #[``weighted_sum, ``mix_finite, ``entropy_mix_le, ``entropy_mix_ge, ``entropy_disjoint] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
