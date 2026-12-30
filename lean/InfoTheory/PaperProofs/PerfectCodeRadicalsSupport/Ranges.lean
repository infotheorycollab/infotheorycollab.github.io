import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.IntegerBounds
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Mixed
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Large
import InfoTheory.PaperProofs.PerfectCodeRadicalsSupport.Vanishing

noncomputable section
namespace InfoTheory.PaperProofs.PerfectCodeRadicals
open Real Filter Topology
open scoped Classical BigOperators



variable {q n r s d k g a b c : ℕ} (H : Params q n r s d k g a b c)
include H


theorem Params.small_k :
    (bigRad (r*s):ℝ) = 1 ∨ ((k:ℝ) = 2 ∧ (bigRad d:ℝ) = 1) ∨ 3 ≤ (k:ℝ) := by
  have hk := H.pk
  by_cases h1 : k = 1
  · have hx : Nat.Coprime (bigRad (r*s)) 9 := by
      apply bigRad_coprime
      intro p hp _ h5 he
      have hd := hp.dvd_of_dvd_pow (show p ∣ 3^2 from he)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hd : bigRad (r*s) ∣ 9 := by simpa [h1] using H.X.1
    have hx' : bigRad (r*s) ∣ 1 := hx.dvd_of_dvd_mul_left (by simpa using hd)
    exact Or.inl (by exact_mod_cast Nat.eq_one_of_dvd_one hx')
  by_cases h2 : k = 2
  · have hd : bigRad d ∣ 1 := by simpa [h2] using H.Y.1
    exact Or.inr (Or.inl ⟨by exact_mod_cast h2, by exact_mod_cast Nat.eq_one_of_dvd_one hd⟩)
  exact Or.inr (Or.inr (by exact_mod_cast (show 3 ≤ k by omega)))

theorem Params.ranges :
    Goal (rad (a*b*c)) (20*(c:ℝ)/(rad (a*b*c):ℝ)^2) := by
  rcases le_or_gt ((k:ℝ)^2) (q:ℝ) with hq|hq
  · have hd : delta q k ≠ 0 := by
      unfold delta
      have h : k^2 ≤ q := by exact_mod_cast hq
      have h' : (k:ℤ)^2 ≤ q := by exact_mod_cast h
      have hk : (1:ℤ) ≤ k := by exact_mod_cast H.pk
      nlinarith
    exact H.scale.large hq (H.delta_bound hd le_rfl hq) H.small_k
  by_cases hd : delta q k = 0
  · exact H.scale.zero (by exact_mod_cast H.delta_zero hd) hq
  obtain ⟨hx,hy⟩ := H.tiny hq
  exact H.scale.mixed (H.delta_bound hd hq.le le_rfl) hx hy

open Lean in
run_cmd do
  for n in #[``Params.small_k, ``Params.ranges] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.PerfectCodeRadicals
end
