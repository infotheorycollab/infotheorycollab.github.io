import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Scale

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.scale : Scale q k g b c (bigRad (r*s)) (bigRad d) (rad (a*b*c))
    ((k:ℝ)/g) (2*(q:ℝ)/rad (a*b*c)) (20*(c:ℝ)/(rad (a*b*c):ℝ)^2) := by
  obtain ⟨h,j,E⟩ := H.normal
  obtain ⟨hg,_,hb,hc,_⟩ := H.positive
  have hp := rad_pos (a*b*c)
  have g₁ : 1 ≤ g := hg
  have gk : g ≤ 5*k+1 := Nat.le_of_dvd (by omega) ⟨h,E.hex.symm⟩
  have xk := Nat.le_of_dvd (show 0 < k+8 by omega) H.X.1
  have yb := Nat.le_of_dvd hb H.Y.2.2.1
  have h₁ := H.right
  rw [H.gc] at h₁
  push_cast at h₁
  have h₂ := H.square
  rw [H.gb] at h₂
  push_cast at h₂
  refine ⟨by exact_mod_cast H.q6, by exact_mod_cast H.pk, by exact_mod_cast g₁,
    by exact_mod_cast hb, by exact_mod_cast hc, by exact_mod_cast bigRad_pos _,
    by exact_mod_cast bigRad_pos _, by exact_mod_cast hp, by exact_mod_cast xk,
    by exact_mod_cast yb, by exact_mod_cast gk, by exact_mod_cast H.support.1,
    by exact_mod_cast H.support.2.1, by exact_mod_cast H.support.2.2,
    ?_,?_,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),
    div_mul_cancel₀ _ (by positivity)⟩
  · have he : (k:ℝ)*q*(q-1:ℝ) < 4*g*c := by
      have he' : (k:ℤ)*q*(q-1:ℤ) < 4*g*c := by linarith
      exact_mod_cast he'
    exact he
  · have he : ((g:ℤ)*b)^2 ≤ (k:ℤ)*q := by linarith [show (1:ℤ) ≤ k by exact_mod_cast H.pk]
    exact_mod_cast he

open Lean in
run_cmd do
  for n in #[``Params.scale] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
