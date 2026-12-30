import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Quadratic

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.large (hqk : K^2 ≤ Q) (hes : X*Y^2 ≤ 9*Q)
    (cases : X = 1 ∨ (K = 2 ∧ Y = 1) ∨ 3 ≤ K) : Goal P W := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have h : P ≤ 162*l*X := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ (6*X*Y)^2 := by rw [← pow_two]; gcongr; exact S.pxy
      _ = 36*X*(X*Y^2) := by ring
      _ ≤ 36*X*(9*Q) := by gcongr
      _ = _ := by linear_combination -162*X*S.lp
  apply S.easy
  rcases cases with h1|⟨h2,hy'⟩|h3
  · rw [h1] at h
    linarith [S.basic.2.2, sq_nonneg W]
  · have e := S.pxy
    rw [hy'] at e
    nlinarith [S.basic.1, S.xk]
  · have e : l*K < 16*W^2 := by
      apply lt_of_mul_lt_mul_right _ (sq_nonneg K)
      calc
        _ = l*K*K^2 := rfl
        _ ≤ l^2*K*Q := by
          have h' : l ≤ l^2 := by nlinarith [S.low.2]
          gcongr
        _ < W^2*(K+8)^2 := S.second
        _ ≤ W^2*(4*K)^2 := by gcongr; linarith
        _ = _ := by ring
    have he : X ≤ 4*K := by linarith [S.xk]
    linarith [mul_le_mul_of_nonneg_left he hl.le, sq_nonneg W]

open Lean in
run_cmd do
  for n in #[``Scale.large] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
