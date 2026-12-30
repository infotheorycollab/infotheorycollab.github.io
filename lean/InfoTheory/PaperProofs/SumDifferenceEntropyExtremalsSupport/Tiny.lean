import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.Residual
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

structure Tiny (q : Weight) : Prop where
  pos : 0 < q.val
  quarter : q.val ≤ 1/4
  large : 100 ≤ ell q
  small : q.val*(ell q)^2 ≤ 1

namespace Tiny
variable {q : Weight} (H : Tiny q)
include H

theorem lp : 0 < ell q := by linarith [H.large]

theorem qL : q.val*ell q ≤ 1 := by
  have hh := H.large
  exact (mul_le_mul_of_nonneg_left (show ell q ≤ (ell q)^2 by nlinarith) H.pos.le).trans H.small

theorem expansion :
    |slope q - approxSlope q.val (ell q)| ≤ 200*q.val/(ell q)^2 := by
  have hd := baseD_pos q H.pos H.quarter
  have hl := H.lp
  have hp := H.pos
  obtain ⟨h₁,h₂⟩ := base_ranges q hp H.quarter
  have he := slope_residual hp H.large H.small h₁ h₂
  rw [slope,div_sub' hd.ne',mul_comm (baseD q),abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply he.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (base_lower q hp H.quarter)
    (by positivity : 0 ≤ 200*q.val/(ell q)^2))
  exact le_of_eq (by field_simp <;> ring)

theorem scaled : |slope q*ell q - 2*log 2| ≤ 8/ell q := by
  have hl := H.lp
  have he := H.expansion
  have h₁ : |slope q - approxSlope q.val (ell q)| * ell q ≤ 2/ell q := by
    apply (mul_le_mul_of_nonneg_right he hl.le).trans
    field_simp
    nlinarith [H.qL,H.large,H.small,H.pos]
  rw [← abs_of_pos hl,← abs_mul,abs_of_pos hl] at h₁
  have h₂ := (model_bounds H.pos H.large H.small).1
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem slope_bounds : 1 ≤ slope q*ell q ∧ slope q*ell q ≤ 2 ∧ slope q ∈ Set.Icc 0 1 := by
  have h := abs_le.mp (H.scaled.trans (show 8/ell q ≤ 1/10 from
    (div_le_iff₀ H.lp).mpr (by linarith [H.large])))
  have h₁ : 1 ≤ slope q*ell q := by linarith [h.1,log_two_gt_d9]
  have h₂ : slope q*ell q ≤ 2 := by linarith [h.2,log_two_lt_d9]
  exact ⟨h₁,h₂,nonneg_of_mul_nonneg_left (zero_le_one.trans h₁) H.lp,
    le_of_mul_le_mul_right (by linarith [H.large]) H.lp⟩
end Tiny

open Lean in
run_cmd do
  for n in #[``Tiny.lp, ``Tiny.qL, ``Tiny.expansion, ``Tiny.scaled, ``Tiny.slope_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
