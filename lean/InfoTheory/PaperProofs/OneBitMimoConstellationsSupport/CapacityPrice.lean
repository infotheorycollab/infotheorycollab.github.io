import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacityKkt
import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.CapacitySymmetry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

/-! The supporting power price for the finite concave Gaussian MIMO capacity. -/

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

open Set

variable {n r : ℕ}

theorem continuousOn_gaussianMimoCapacity (H : Fin r → Fin n → ℝ) :
    ContinuousOn (gaussianMimoCapacity H) (Ioi 0) := by
  simpa only [interior_Ici] using (concaveOn_gaussianMimoCapacity H).continuousOn_interior

/-- At every positive budget, the capacity has a nonnegative supergradient. -/
theorem gaussianMimoCapacity_has_supergradient (H : Fin r → Fin n → ℝ) {P : ℝ} (hP : 0 < P) :
    ∃ price ≥ 0, GaussianPowerSupergradient H P price := by
  let C := gaussianMimoCapacity H
  let secant := fun Q => (C Q - C P) / (Q - P)
  let slopes := secant '' Ioi P
  have hconc : ConcaveOn ℝ (Ici 0) C := concaveOn_gaussianMimoCapacity H
  have hmono : MonotoneOn C (Ici 0) := monotoneOn_gaussianMimoCapacity H
  have hright (Q : ℝ) (hQ : P < Q) : 0 ≤ secant Q :=
    div_nonneg (sub_nonneg.mpr (hmono hP.le (hP.trans hQ).le hQ.le)) (sub_nonneg.mpr hQ.le)
  have hnon : slopes.Nonempty := ⟨secant (P + 1), P + 1, by simp, rfl⟩
  have hbdd : BddAbove slopes := by
    refine ⟨(C P - C 0) / P, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    simpa only [sub_zero] using hconc.slope_anti_adjacent
      (mem_Ici.mpr (le_rfl : (0 : ℝ) ≤ 0)) (mem_Ici.mpr (hP.trans hQ).le) hP hQ
  have hprice : 0 ≤ sSup slopes := by
    obtain ⟨_, Q, hQ, rfl⟩ := hnon
    exact (hright Q hQ).trans (le_csSup hbdd ⟨Q, hQ, rfl⟩)
  refine ⟨sSup slopes, hprice, fun Q hQ => ?_⟩
  rcases lt_trichotomy Q P with hlt | he | hgt
  · have hle : sSup slopes ≤ (C P - C Q) / (P - Q) := by
      refine csSup_le hnon ?_
      rintro _ ⟨R, hR, rfl⟩
      exact hconc.slope_anti_adjacent (mem_Ici.mpr hQ) (mem_Ici.mpr (hP.trans hR).le) hlt hR
    have h := (le_div_iff₀ (sub_pos.mpr hlt)).mp hle
    change C Q ≤ C P + sSup slopes * (Q - P)
    nlinarith only [h]
  · rw [he, sub_self, mul_zero, add_zero]
  · have hle : secant Q ≤ sSup slopes := le_csSup hbdd ⟨Q, hgt, rfl⟩
    have h := (div_le_iff₀ (sub_pos.mpr hgt)).mp hle
    change C Q ≤ C P + sSup slopes * (Q - P)
    linarith only [h]

end InfoTheory.PaperProofs.OneBitMimoConstellations

open InfoTheory.PaperProofs.OneBitMimoConstellations in
run_cmd do
  for result in [``continuousOn_gaussianMimoCapacity, ``gaussianMimoCapacity_has_supergradient] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
