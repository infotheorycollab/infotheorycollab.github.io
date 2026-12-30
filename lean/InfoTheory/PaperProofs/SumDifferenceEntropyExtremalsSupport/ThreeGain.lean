import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.SlopeCost
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real

open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport
open GroupPMF
open scoped Classical
variable {α G : Type} [AddCommGroup G]

theorem three_gain {q : Weight} (H : Tiny q) :
    |gain q (R₃ q)-q.val^2*log 2| * ell q ≤ 30*q.val^2 := by
  have h := H.pos
  have hl := H.lp
  have hk := H.quarter
  have h₀ : 0 < (R₃ q).pmf 1 := by rw [three_one]; linarith
  have he := minus_error q h hk (three_finite q) (three_zero q) h₀
  obtain ⟨ha,hb⟩ := plus_hidden q h hk (three_finite q) h₀ (by norm_num)
  rw [three_one] at he hb
  obtain ⟨hc,hd⟩ := three_collision H
  obtain ⟨hu,hg⟩ := gain_bounds q h hk (three_finite q) (three_zero q) H.slope_bounds.2.2
  have hm : (R₃ q).entropy ≤ q.val*ell q := by
    linarith only [(three_size H).2.1,mul_le_mul_of_nonneg_left H.large h.le,h]
  have hq : q.val^3*ell q ≤ q.val^2 := by
    linarith only [mul_le_mul_of_nonneg_left H.qL (sq_nonneg q.val)]
  have hq' : q.val^3*ell q^2 ≤ q.val^2 := by
    linarith only [mul_le_mul_of_nonneg_left H.small (sq_nonneg q.val)]
  have ht : q.val^3*ell q*log 2 ≤ q.val^2 :=
    (mul_le_of_le_one_right (by positivity) (show log 2 ≤ 1 by linarith [log_two_lt_d9])).trans hq
  have hh := three_cost H
  rw [← abs_of_pos hl,← abs_mul,abs_le] at hh ⊢
  simp only [ell] at *
  constructor
  · linarith only [hh.2,ht,hq',sq_nonneg q.val,
      mul_le_mul_of_nonneg_right (hg (three_J q)) hl.le,
      mul_le_mul_of_nonneg_right (hc.trans ha) hl.le,
      mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg q.val) hl.le)]
  linarith only [hh.1,hq,hq',sq_nonneg q.val,
    mul_le_mul_of_nonneg_right hu hl.le,mul_le_mul_of_nonneg_right he hl.le,
    mul_le_mul_of_nonneg_right hb hl.le,mul_le_mul_of_nonneg_right hd hl.le,
    mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg q.val) hl.le)]

open Lean in
run_cmd do
  for n in #[``three_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
