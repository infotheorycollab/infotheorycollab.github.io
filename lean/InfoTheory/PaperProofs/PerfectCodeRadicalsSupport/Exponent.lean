import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Quadratic

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.elementary (e : Goal P W) :
    max (P^(9/4:ℝ)/520) (P^(16/7:ℝ)/800) < C := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  rw [max_lt_iff]
  constructor
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 520)]
    apply lt_of_pow_lt_pow_left₀ 4 (by positivity)
    rw [← Real.rpow_mul_natCast hp.le, show (9/4:ℝ)*(4:ℕ) = ((9:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    calc
      _ = P*P^8 := by ring
      _ < 26^4*W^4*P^8 := mul_lt_mul_of_pos_right e.1 (by positivity)
      _ = (26*(W*P^2))^4 := by ring
      _ = _ := by rw [S.wp]; ring
  · rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 800)]
    apply lt_of_pow_lt_pow_left₀ 7 (by positivity)
    rw [← Real.rpow_mul_natCast hp.le, show (16/7:ℝ)*(7:ℕ) = ((16:ℕ):ℝ) by norm_num,
      Real.rpow_natCast]
    calc
      _ = P^2*P^14 := by ring
      _ < 40^7*W^7*P^14 := mul_lt_mul_of_pos_right e.2 (by positivity)
      _ = (40*(W*P^2))^7 := by ring
      _ = _ := by rw [S.wp]; ring

theorem Scale.bound_W (e : Goal P W) (h : C ≤ P^(23/11:ℝ)) : W < 460 := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have h' : W^11 ≤ 20^11*P := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 22)
    calc
      _ = (W*P^2)^11 := by ring
      _ = 20^11*C^11 := by rw [S.wp, mul_pow]
      _ ≤ 20^11*(P^(23/11:ℝ))^11 := by gcongr
      _ = _ := by
        rw [← Real.rpow_mul_natCast hp.le, show (23/11:ℝ)*(11:ℕ) = ((23:ℕ):ℝ) by norm_num,
          Real.rpow_natCast]
        ring
  apply lt_of_pow_lt_pow_left₀ 15 (by norm_num)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ W^7 by positivity)
  calc
    _ = (W^11)^2 := by ring
    _ ≤ (20^11*P)^2 := by gcongr
    _ = 20^22*P^2 := by ring
    _ < 20^22*(40^7*W^7) := mul_lt_mul_of_pos_left e.2 (by positivity)
    _ = (20^22*40^7)*W^7 := by ring
    _ ≤ _ := by gcongr; norm_num

open Lean in
run_cmd do
  for n in #[``Scale.elementary, ``Scale.bound_W] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
