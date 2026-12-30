import InfoTheory.PaperProofs.SumDifferenceEntropyExtremalsSupport.LogSmall
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
open Real


open InfoTheory.PaperProofs.DiscreteEpiSubgroupsOrdersSupport.GroupPMF

theorem left_piece {x y q : ℝ} (hx : 1/2 ≤ x) (hy : 0 < y)
    (hk : y ≤ q) :
    y*(1-2*q) ≤ x*log ((x+y)/x) := by
  have hx' : 0 < x := by linarith
  have hs := add_pos hx' hy
  apply le_trans _ (mul_le_mul_of_nonneg_left (log_ratio_lower hs hx') hx'.le)
  have h₁ : 1-2*q ≤ x/(x+y) := by
    rw [le_div_iff₀ hs]
    nlinarith
  exact (mul_le_mul_of_nonneg_left h₁ hy.le).trans_eq (by field_simp; ring)

theorem right_piece {x y q : ℝ} (hq : 0 < q) (hk : q ≤ 1/4)
    (hx : (1-q)^2 ≤ x) (hy : 0 < y) (hu : y ≤ q^2) :
    y*(2*(-log q)-4*q) ≤ y*log ((x+y)/y) := by
  have hp : 0 < 1-q := by linarith
  have h := log_le_log (by positivity : 0 < (1-q)^2) (hx.trans (le_add_of_nonneg_right hy.le))
  have h' := log_le_log hy hu
  rw [log_pow] at h h'
  rw [log_div (by nlinarith) hy.ne']
  apply mul_le_mul_of_nonneg_left _ hy.le
  norm_num at h h'
  linarith [log_loss hq.le (by linarith)]

theorem origin_overlap {y q ε : ℝ} (hq : 0 < q) (hk : q ≤ 1/4)
    (hy : 0 < y) (hu : y ≤ q^2) (hl : q^2*(1-2*ε) ≤ y) :
    binEnt (q^2) - overlap ((1-q)^2) y ≤
      6*q^3 + 2*ε*q^2*(2*(-log q)+1) := by
  have hx : 1/2 ≤ (1-q)^2 := by nlinarith
  rw [overlap_formula (by linarith : 0 < (1-q)^2) hy]
  have h₁ := left_piece hx hy (hu.trans (show q^2 ≤ q by nlinarith))
  have h₂ := right_piece hq hk le_rfl hy hu (x := (1-q)^2)
  have h₃ := (small_h (by positivity : 0 < q^2) (by nlinarith)).2
  rw [log_pow] at h₃
  norm_num at h₃
  have h₄ := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*(-log q)+1 by
    linarith [quarter_log hq hk,log_two_gt_d9])
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right hu hq.le]

open Lean in
run_cmd do
  for n in #[``left_piece, ``right_piece, ``origin_overlap] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SumDifferenceEntropyExtremals
end
