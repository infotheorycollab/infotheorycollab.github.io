import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Cast
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Tiny

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



theorem abs_bound {x : ℕ} {u : ℤ} (hd : (x:ℤ) ∣ u) (hu : u ≠ 0) {v : ℝ}
    (h₁ : (u:ℝ) ≤ v) (h₂ : -(u:ℝ) ≤ v) : (x:ℝ) ≤ v := by
  have he : x ≤ u.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hu) (natAbs_iff.mpr hd)
  have he' : (x:ℝ) ≤ u.natAbs := by exact_mod_cast he
  exact he'.trans (by rw [Nat.cast_natAbs, Int.cast_abs]; exact abs_le.mpr ⟨by linarith,h₁⟩)

variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.tiny (he : (q:ℝ) < (k:ℝ)^2) :
    (bigRad (r*s):ℝ) < 2300*((k:ℝ)/g)^2 ∧
    (bigRad d:ℝ) < 30*((k:ℝ)/g)^2 := by
  obtain ⟨h,j,E⟩ := H.normal
  have h3 : 3 ≤ (k:ℝ) := by
    have h3' : 3 ≤ k := by
      have : q < k^2 := by exact_mod_cast he
      nlinarith [H.q6]
    exact_mod_cast h3'
  have e₁ : (g:ℝ)*h = 5*k+1 := by exact_mod_cast E.hex
  have e₂ : (g:ℝ)^2*j = (q:ℝ)-25*k-11 := by
    have := congrArg (Int.cast : ℤ → ℝ) E.jex
    push_cast at this
    exact this
  have e₃ : (b:ℝ)^2 = (h:ℝ)^2+(k:ℝ)*j := by
    have := congrArg (Int.cast : ℤ → ℝ) E.bex
    push_cast at this
    exact this
  obtain ⟨a₁,a₂,a₃,a₄⟩ := H.scale.tiny he h3 h j e₁ e₂ e₃
  constructor
  · refine lt_of_le_of_lt (abs_bound (H.X_dvd E) ?_ ?_ ?_) a₄
    · intro e
      have := congrArg (Int.cast : ℤ → ℝ) e
      push_cast at this
      linarith
    · push_cast; linarith
    · push_cast; linarith
  · refine lt_of_le_of_lt (abs_bound (H.Y_dvd E) ?_ ?_ ?_) a₂
    · intro e
      have := congrArg (Int.cast : ℤ → ℝ) e
      push_cast at this
      linarith
    · push_cast; linarith
    · push_cast; linarith

theorem Params.delta_bound (hd : delta q k ≠ 0) {v : ℝ} (hq : (q:ℝ) ≤ v)
    (hk : (k:ℝ)^2 ≤ v) :
    (bigRad (r*s):ℝ)*(bigRad d:ℝ)^2 ≤ 9*v := by
  have e : (1:ℝ) ≤ k := by exact_mod_cast H.pk
  have e' : (0:ℝ) ≤ q := by positivity
  have hi : (((bigRad (r*s)*bigRad d^2:ℕ)):ℝ) ≤ 9*v := by
    apply abs_bound H.squared hd <;> unfold delta <;> push_cast <;> nlinarith
  push_cast at hi
  exact hi

open Lean in
run_cmd do
  for n in #[``abs_bound, ``Params.tiny, ``Params.delta_bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
