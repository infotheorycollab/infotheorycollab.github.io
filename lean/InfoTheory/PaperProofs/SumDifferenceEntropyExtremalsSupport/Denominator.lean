import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Obstruction
import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Tangent
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem J_bounds {P : GroupPMF G} (hp : P.HasFiniteEntropy) :
    J P ∈ Set.Icc 0 (log 2) := by
  have h := info_bounds half hp (reflect_finite hp)
  have he : J P = info half P (reflect P) := by
    unfold J info
    rw [reflect_entropy]
    ring
  rw [he]
  exact ⟨h.1,h.2.trans (bin_bound _)⟩

theorem minus_mix (d : Weight) {A B : GroupPMF G} (hb : B.HasFiniteEntropy)
    (ha : A.HasFiniteEntropy) :
    d.val^2 * minus A - log 2 ≤ minus (mix d B A) := by
  obtain ⟨e,he,h⟩ := two_labels d hb ha (reflect_finite hb) (reflect_finite ha)
  unfold minus
  rw [reflect_mix,h]
  have h₀ := sub_nonneg.mpr d.property.2
  have h₁ := entropy_conv_ge_left B (reflect B) hb (reflect_finite hb)
  have h₂ := entropy_conv_ge_left B (reflect A) hb (reflect_finite ha)
  have h₃ := entropy_conv_ge_left A (reflect B) ha (reflect_finite hb)
  unfold mean
  linarith only [he.1,bin_bound d,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-d.val)),
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg d.property.1 h₀),
    mul_le_mul_of_nonneg_left h₃ (mul_nonneg d.property.1 h₀)]

theorem denominator (q d : Weight) {R B A : GroupPMF G}
    (hz : R.pmf 0 = 0) (hr : R = mix d B A) (hb : B.HasFiniteEntropy)
    (ha : A.HasFiniteEntropy) :
    q.val*(1-q.val)*d.val*A.entropy + (q.val*d.val)^2*minus A +
    (F q - q.val^2*log 2) ≤ minus (spike q R) := by
  have hf : R.HasFiniteEntropy := hr.symm ▸ mix_finite d hb ha
  have h := tail_decomposition q hf hz
  rw [h.1]
  have h₀ := mul_nonneg q.property.1 (sub_nonneg.mpr q.property.2)
  have h₁ : d.val*A.entropy ≤ R.entropy := by
    rw [hr]
    exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr d.property.2)
      B.entropy_nonneg)).trans (entropy_mix_ge d hb ha)
  have h₂ : d.val^2*minus A - log 2 ≤ minus R := hr.symm ▸ minus_mix d hb ha
  linarith only [mul_le_mul_of_nonneg_left h₁ h₀,
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg q.val),
    mul_nonneg h₀ (J_bounds hf).1,h.2.2.1.1]

open Lean in
run_cmd do
  for n in #[``J_bounds, ``minus_mix, ``denominator] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
