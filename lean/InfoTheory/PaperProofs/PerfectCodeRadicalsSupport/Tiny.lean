import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Scale

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {Q K G B C X Y P t l W : ℝ} (S : Scale Q K G B C X Y P t l W)
include S


theorem Scale.tiny (hqk : Q < K^2) (h3 : 3 ≤ K)
    (u v : ℝ) (hu : G*u = 5*K+1) (hv : G^2*v = Q-25*K-11)
    (hb' : B^2 = u^2 + K*v) :
    0 < u^2+v ∧ u^2+v < 30*t^2 ∧ 0 < 21*u^2-169*v ∧ 21*u^2-169*v < 2300*t^2 := by
  obtain ⟨hq,hk,hg,hb,hc,hx,hy,hp,ht,hl,hw⟩ := S.positive
  have hu₀ : 5*t < u := by
    apply lt_of_mul_lt_mul_left _ hg.le
    linarith only [S.tg,hu]
  have hu₁ : 3*u ≤ 16*t := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [S.tg,hu,h3]
  have hu₂ : u^2 < 29*t^2 := by nlinarith
  have hu₃ : 25*t^2 < u^2 := by nlinarith
  have hv₀ : v < t^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg G)
    rw [hv, ← mul_pow, mul_comm G t, S.tg]
    linarith
  have hv₁ : 0 < u^2 + 3*v := by
    by_cases e : v < 0
    · nlinarith [sq_pos_of_pos hb, mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr h3) e.le]
    · nlinarith
  have ht' := sq_pos_of_pos ht
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [hu₂,hu₃,hv₀,hv₁,ht']

open Lean in
run_cmd do
  for n in #[``Scale.tiny] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
