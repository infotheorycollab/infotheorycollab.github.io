import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EmpiricalOutput
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.OutputReduction
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.LemmaTranslation
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open Real InfoTheory Filter Topology MeasureTheory
open InfoTheory.PaperProofs.DeletionSubstitutionLoss.Bridge
open Profile (cells width)

theorem lag_small {T : ℝ} (hT : 2 ≤ T) :
    DeletionSubstitutionLoss.lag T ≤ 1/8 := by
  have hp : 0 < T := by linarith
  rw [DeletionSubstitutionLoss.lag,← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    ((show (8:ℝ) ≤ 2^24 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hT _))

theorem output_estimate : OutputEstimate := by
  intro p T hT ε he
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hp : 0 < (T:ℝ) := by linarith
  have hd : 0 < cell T := by unfold cell; positivity
  let s := DeletionSubstitutionLoss.lag T
  have hs : 0 < s := by unfold s DeletionSubstitutionLoss.lag; positivity
  have hm : 1 ≤ width T := by
    have hh : 2 ≤ T^26 := hT.trans (Nat.le_self_pow (by decide) T)
    unfold width
    omega
  obtain ⟨u,hu,hu',hv,hv'⟩ := root_scale hs (lag_small ht)
  have hh : u = s^(1/5:ℝ) := by
    have ha : (s^(1/5:ℝ))^2 = s^(2/5:ℝ) := by
      rw [← Real.rpow_mul_natCast hs.le]
      norm_num
    nlinarith [show 0 < s^(1/5:ℝ) by positivity]
  obtain ⟨h₁,h₂⟩ := Profile.grid_size hT
  filter_upwards [empirical_output p ht (by positivity : 0 < (T:ℝ)^2) hd hs h₁ h₂ hm
    hu hu' hv he] with j hj
  intro hr hq P hP
  have h := hj hr hq P hP
  rw [← Profile.atom_divergence,hh,
    show 2000*(T:ℝ)*T^2*s^(1/5:ℝ) = T*outMargin T by unfold outMargin s; ring] at h
  exact h

theorem converse_estimate (p : Path) {T : ℕ} (hT : 2 ≤ T) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, lowerTarget T - ε ≤ loss p j :=
  converse_of_output output_estimate p hT he

run_cmd do
  for result in #[``lag_small, ``output_estimate, ``converse_estimate] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
