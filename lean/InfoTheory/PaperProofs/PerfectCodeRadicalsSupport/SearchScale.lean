import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Quadratic

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.box (h : W < 460) {D : ℝ} (hd : 0 < D) (he : 460*(K+8) ≤ D*K) :
    Q ≤ D^2*K ∧ B ≤ t*D ∧ G*B ≤ K*D := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have hk' : 0 < K+8 := by positivity
  have hq' : Q ≤ D^2*K := by
    apply le_of_mul_le_mul_left _ hk
    calc
      _ ≤ l^2*K*Q := by
        have hl' : 1 ≤ l^2 := by nlinarith [S.low.2]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hk.le hl') hq.le
      _ ≤ W^2*(K+8)^2 := S.second.le
      _ = (W*(K+8))^2 := by ring
      _ ≤ (D*K)^2 := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right h.le hk'.le).trans he) _
      _ = _ := by ring
  have hb' : B ≤ t*D := by
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_right _ hk
    calc
      _ ≤ t^2*Q := S.gap_sq
      _ ≤ t^2*(D^2*K) := by gcongr
      _ = _ := by ring
  refine ⟨hq',hb',?_⟩
  calc
    _ ≤ G*(t*D) := by gcongr
    _ = _ := by linear_combination D*S.tg

theorem Scale.bounds (h : W < 460) (hj : G^2 ≤ max Q (25*K+11)) :
    K < 460*G ∧ G ≤ 460*920^2 ∧ B ≤ 460*920 ∧
    G*B ≤ K*(if 8 ≤ K then 920 else 4140) := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have ht' := lt_trans S.basic.2.1 h
  have hk' : K < 460*G := by rw [← S.tg]; gcongr
  refine ⟨hk',?_⟩
  split_ifs with h8
  · obtain ⟨e₁,e₂,e₃⟩ := S.box h (D := 920) (by norm_num) (by linarith)
    have he : G^2 ≤ 920^2*K := hj.trans (max_le e₁ (by linarith))
    refine ⟨?_,by linarith,e₃⟩
    apply le_of_mul_le_mul_right _ hg
    linarith
  · obtain ⟨_,e₂,e₃⟩ := S.box h (D := 4140) (by norm_num) (by linarith [S.k1])
    have ht₀ : t ≤ K := by nlinarith [S.tg,S.g1]
    exact ⟨by linarith [S.gk], by linarith, e₃⟩

open Lean in
run_cmd do
  for n in #[``Scale.box, ``Scale.bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
