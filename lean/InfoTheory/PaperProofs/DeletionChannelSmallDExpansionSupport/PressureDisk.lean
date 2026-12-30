import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.FinitePressure
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RealSweep
import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.Localization

/-! A common family of explicit holomorphic functions for the real approximation. The consecutive-scale estimate remains separate. -/
noncomputable section
open Finset Real Matrix
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral

open Context Reset

theorem pressure_zero {L : ℕ} (hl : 6 ≤ L) : finitePressure L 0 = 0 := by
  have hv (y : ℕ → Bool) : potential L y 0 = 0 := by
    have ht := (potential_bounds hl
      (show ‖(0:ℂ)‖ ≤ (1/100:ℝ)/L by rw [norm_zero]; positivity) y).1
    simpa using ht
  have he (x y) : perturbation L 0 x y = 0 := by simp [perturbation,defect,sweep,hv]
  have hr : root (perturbation L 0) = 1 := by simp [root,multiplier,action,uniform,he]
  simp [finitePressure,blockPressure,hr]

theorem real_match {L : ℕ} (hl : 6 ≤ L) {d t : ℝ} {r : Word (7*L) → ℝ}
    (hd : 0 ≤ d) (hu : d ≤ (1/10000000:ℝ)/L) (ht : 0 < t) (hr : ∀ i, 0 < r i)
    (he : transition shift (base (V L d)) *ᵥ r = t • r) :
    finitePressure L d = (pressure t d : ℂ) := by
  have hh : perturbation L d = defect (fun x => (V L d x:ℂ)) := by
    simp only [perturbation,V,real_potential]
  have ha := deletion_energy hl (z := d) (by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd])
  rw [finitePressure,hh]
  rw [hh] at ha
  exact pressure_match (by omega) ha ht hr he

theorem pressure_disk :
    ∃ b c C : ℝ, 0 < b ∧ 0 < c ∧ 0 < C ∧ ∀ L : ℕ, 1000 ≤ L →
      AnalyticOnNhd ℂ (finitePressure L) {z | ‖z‖ ≤ b/L} ∧ finitePressure L 0 = 0 ∧
      (∀ z : ℂ, ‖z‖ ≤ b/L → ‖finitePressure L z‖ ≤ 4) ∧
      (∀ d : ℝ, 0 ≤ d → d ≤ b/(L*log L) →
        ‖(excess d:ℂ) - finitePressure L d‖ ≤ C * exp (-c*L)) := by
  obtain ⟨b,c,C,hb,hc,hC,ha⟩ := capacity_approx
  refine ⟨min b (1/20000000),c,C,by positivity,hc,hC,?_⟩
  intro L hl
  have hl' : 6 ≤ L := by omega
  have hs := div_le_div_of_nonneg_right (min_le_right b (1/20000000:ℝ)) (Nat.cast_nonneg L)
  obtain ⟨hh,hv⟩ := finite_holomorphic hl'
  refine ⟨fun z hz => hh z (le_trans hz hs),pressure_zero hl',fun z hz => hv z (hz.trans hs),?_⟩
  intro d hd hu
  have hlr : (1000:ℝ) ≤ L := by exact_mod_cast hl
  have hg : 1 ≤ log L := by
    rw [← exp_le_exp,exp_log (by positivity : (0:ℝ) < L)]
    linarith [exp_one_lt_three]
  have hp : 0 < L * log L := by positivity
  obtain ⟨t,r,ht,hr,he,he'⟩ := ha L hl d hd
    (hu.trans (div_le_div_of_nonneg_right (min_le_left _ _) hp.le))
  have hd' : d ≤ (1/10000000:ℝ)/L := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < L)]
    rw [le_div_iff₀ hp] at hu
    linarith [hu.trans (min_le_right _ _),
      mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ d * L)]
  rw [real_match hl' hd hd' ht hr he,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact he'

open Lean in
run_cmd do
  for nm in #[``pressure_zero,``real_match,``pressure_disk] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Spectral
end
