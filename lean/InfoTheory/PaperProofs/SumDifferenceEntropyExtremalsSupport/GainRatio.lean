import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.ScaleD
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem gain_ratio {q : Weight} (H : Tiny q) {R : GroupPMF G}
    (hr : R.HasFiniteEntropy) (hz : R.pmf 0 = 0) (hm : R.entropy ≤ 1)
    {c : ℝ} (hc : |c| ≤ 1)
    (hg : |gain q R - q.val^2*c| * ell q ≤ 30*q.val^2) :
    |1-rho (spike q R)-slope q - c*q.val/ell q| ≤ 80*q.val/(ell q)^2 := by
  let D := minus (spike q R)
  have h := H.pos
  have hl := H.lp
  obtain ⟨hd,hu⟩ := scale_D H hr hz
  have hD : q.val*ell q/2 ≤ D := by
    unfold D
    linarith only [hd,mul_le_mul_of_nonneg_left H.large h.le,h]
  have hp : 0 < D := (by positivity : 0 < q.val*ell q/2).trans_le hD
  have he : |q.val*ell q-D| ≤ 8*q.val := by
    unfold D
    rw [abs_le]
    constructor <;> linarith [hu hm]
  have ht := mul_le_mul (mul_le_mul_of_nonneg_right hc h.le) he (abs_nonneg _)
    (by positivity : 0 ≤ 1*q.val)
  rw [← abs_of_pos h,← abs_mul,abs_of_pos h,← abs_mul] at ht
  rw [← abs_of_pos hl,← abs_mul] at hg
  have h₁ : |gain q R*ell q - c*q.val*D| ≤ 40*q.val^2 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hg).1,(abs_le.mp hg).2,
      (abs_le.mp ht).1,(abs_le.mp ht).2,sq_nonneg q.val]
  have h₂ : 1-rho (spike q R)-slope q - c*q.val/ell q =
      (gain q R*ell q - c*q.val*D)/(D*ell q) := by
    rw [eq_div_iff (mul_pos hp hl).ne']
    unfold gain
    change _ = (1-rho (spike q R)-slope q)*D*ell q - _
    field_simp
  rw [h₂,abs_div,abs_of_pos (mul_pos hp hl),div_le_iff₀ (mul_pos hp hl)]
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hD hl.le) (by positivity : 0 ≤ 80*q.val/(ell q)^2)))
  exact le_of_eq (by field_simp <;> ring)

open Lean in
run_cmd do
  for n in #[``gain_ratio] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
