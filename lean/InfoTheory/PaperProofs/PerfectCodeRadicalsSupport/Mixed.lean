import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Quadratic

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.mixed (hxy : X*Y^2 ≤ 9*K^2) (hx' : X < 2300*t^2)
    (hy' : Y < 30*t^2) : Goal P W := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have tw := S.basic.2.1
  have h₁ : P < 13800*t^2*Y := by
    linarith only [S.pxy,mul_lt_mul_of_pos_right hx' hy]
  constructor
  · calc
      _ < _ := h₁
      _ ≤ 13800*t^2*(30*t^2) := by gcongr
      _ = 414000*t^4 := by ring
      _ < 26^4*W^4 := by gcongr; norm_num
  have h₂ : P < 864*t*K := by
    have he : P^2 < (864*t*K)^2 := by
      calc
        _ ≤ (6*X*Y)^2 := by gcongr; exact S.pxy
        _ = 36*X*(X*Y^2) := by ring
        _ ≤ 36*(2300*t^2)*(9*K^2) := by gcongr
        _ = 745200*(t*K)^2 := by ring
        _ < 746496*(t*K)^2 := by gcongr; norm_num
        _ = _ := by ring
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) he
  have h₃ : P*K < (13800^2/2)*t^6*l := by
    apply lt_of_mul_lt_mul_right _ hp.le
    calc
      _ = P^2*K := by ring
      _ < (13800*t^2*Y)^2*K := by gcongr
      _ ≤ (13800*t^2*B)^2*K := by gcongr; exact S.yb
      _ = 13800^2*t^4*(B^2*K) := by ring
      _ ≤ 13800^2*t^4*(t^2*Q) := mul_le_mul_of_nonneg_left S.gap_sq (by positivity)
      _ = _ := by linear_combination -(13800^2/2)*t^6*S.lp
  have h₄ : t*l < W := by
    linarith only [S.first, mul_le_mul_of_nonneg_left
      (show l ≤ l^2 by nlinarith [S.low.2]) ht.le]
  apply lt_of_mul_lt_mul_right _ hk.le
  calc
    _ = (P*K)*P := by ring
    _ < ((13800^2/2)*t^6*l)*(864*t*K) := by gcongr
    _ = (432*13800^2)*t^6*(t*l)*K := by ring
    _ ≤ 40^7*W^6*W*K := by gcongr; norm_num
    _ = _ := by ring

open Lean in
run_cmd do
  for n in #[``Scale.mixed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
