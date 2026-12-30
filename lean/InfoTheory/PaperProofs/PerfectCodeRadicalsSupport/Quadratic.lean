import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Scale

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



def Goal (P W : ℝ) := P < 26^4*W^4 ∧ P^2 < 40^7*W^7

variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.basic : 1/6 < W ∧ t < W ∧ l ≤ 36*W^2 := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have e := S.low.1
  have f := S.low.2
  have hz : 1 ≤ l^2 := by nlinarith
  have h : t < W := lt_of_le_of_lt (by nlinarith [mul_le_mul_of_nonneg_left hz ht.le]) S.first
  refine ⟨lt_of_le_of_lt e h,h,?_⟩
  have h₁ : l ≤ 6*W := by
    nlinarith [S.first, mul_le_mul_of_nonneg_right e (sq_nonneg l)]
  nlinarith

theorem Scale.easy (h : P ≤ 11000*W^2) : Goal P W := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have h₁ := S.basic.1
  constructor
  · calc
      _ ≤ _ := h
      _ < 26^4*((1/6)^2*W^2) := by
        have := sq_pos_of_pos hw
        linarith only [this]
      _ ≤ 26^4*(W^2*W^2) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ (11000*W^2)^2 := by gcongr
      _ < 40^7*((1/6)^3*W^4) := by
        have := pow_pos hw 4
        linarith only [this]
      _ ≤ 40^7*(W^3*W^4) := by gcongr
      _ = _ := by ring

theorem Scale.zero (h : G ≤ 24) (h' : Q < K^2) : Goal P W := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  apply S.easy
  have hk' : K ≤ 24*W := by nlinarith [S.tg,S.basic.2.1]
  nlinarith [S.pq, sq_nonneg W]

open Lean in
run_cmd do
  for n in #[``Goal, ``Scale.basic, ``Scale.easy, ``Scale.zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
