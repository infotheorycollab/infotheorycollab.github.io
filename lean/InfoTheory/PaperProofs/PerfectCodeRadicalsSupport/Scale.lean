import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Targets

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



structure Scale (Q K G B C X Y P t l W : ℝ) : Prop where
  q6 : 6 ≤ Q
  k1 : 1 ≤ K
  g1 : 1 ≤ G
  bp : 0 < B
  cp : 0 < C
  xp : 0 < X
  yp : 0 < Y
  pp : 0 < P
  xk : X ≤ K+8
  yb : Y ≤ B
  gk : G ≤ 5*K+1
  pq : P ≤ 2*Q
  pb : P ≤ 2*(K+8)*B
  pxy : P ≤ 6*X*Y
  size : K*Q*(Q-1) < 4*G*C
  gap : (G*B)^2 ≤ K*Q
  tg : t*G = K
  lp : l*P = 2*Q
  wp : W*P^2 = 20*C

variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S

theorem Scale.positive : 0 < Q ∧ 0 < K ∧ 0 < G ∧ 0 < B ∧ 0 < C ∧ 0 < X ∧
    0 < Y ∧ 0 < P ∧ 0 < t ∧ 0 < l ∧ 0 < W := by
  have hq : 0 < Q := by linarith [S.q6]
  have hk : 0 < K := by linarith [S.k1]
  have hg : 0 < G := by linarith [S.g1]
  have hp := S.pp
  have hc := S.cp
  exact ⟨hq,hk,hg,S.bp,hc,S.xp,S.yp,hp,
    pos_of_mul_pos_left (S.tg.symm ▸ hk) hg.le,
    pos_of_mul_pos_left (by rw [S.lp]; positivity) hp.le,
    pos_of_mul_pos_left (by rw [S.wp]; positivity) (sq_nonneg _)⟩

theorem Scale.low : 1/6 ≤ t ∧ 1 ≤ l := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  constructor
  · apply le_of_mul_le_mul_right _ hg
    rw [S.tg]
    linarith [S.gk,S.k1]
  · apply le_of_mul_le_mul_right _ hp
    rw [S.lp,one_mul]
    exact S.pq

theorem Scale.gap_sq : B^2*K ≤ t^2*Q := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
  calc
    _ = (G*B)^2*K := by ring
    _ ≤ K*Q*K := mul_le_mul_of_nonneg_right S.gap hk.le
    _ = _ := by linear_combination -Q*(t*G+K)*S.tg

theorem Scale.first : t*l^2 < W := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ P^2*G by positivity)
  calc
    _ = K*(2*Q)^2 := by rw [← S.lp, ← S.tg]; ring
    _ < 5*(K*Q*(Q-1)) := by
      have e := mul_pos (mul_pos hk hq) (show 0 < Q-5 by linarith [S.q6])
      linarith only [e]
    _ < 5*(4*G*C) := by linarith only [S.size]
    _ = _ := by linear_combination -G*S.wp

theorem Scale.second : l^2*K*Q < W^2*(K+8)^2 := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have e : l*t*Q < W*(K+8)*B := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (2:ℝ) by positivity)
    calc
      _ = t*l^2*P := by linear_combination -l*t*S.lp
      _ < W*P := mul_lt_mul_of_pos_right S.first hp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left S.pb hw.le]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ t^2*Q by positivity)
  calc
    _ = (l*t*Q)^2*K := by ring
    _ < (W*(K+8)*B)^2*K := by gcongr
    _ = W^2*(K+8)^2*(B^2*K) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left S.gap_sq (by positivity)

open Lean in
run_cmd do
  for n in #[``Scale.positive, ``Scale.low, ``Scale.gap_sq, ``Scale.first, ``Scale.second] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
