import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.PairChannel

namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss
open InfoTheory InfoTheory.Bridge Real

/-- Quantitative gap at every interior bias. This needs no limiting
hypothesis and does not assume attainment of a channel capacity. -/
theorem interior_gap {ρ : ℝ} (hr : ρ ∈ Interior) :
    0 < min (revealed ρ/8) (revealed (ρ^2/2)/4) ∧
    min (revealed ρ/8) (revealed (ρ^2/2)/4) ≤ revealed ρ - limitRate ρ := by
  have hp := hr.1
  have hl := hr.2
  refine ⟨(strict_gap (prior ProbDist.uniform) hp hl).1, ?_⟩
  apply le_sub_comm.mpr
  apply le_trans (limitRate_le ρ half)
  apply le_trans (capacity_le ρ _ (show (0:ℕ) < 2 by decide))
  unfold rate
  rw [dite_eq_left ⟨hr,half⟩, show (↑(2:ℕ) : ℝ)*(1/2) = 1 by norm_num, div_one]
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [← le_div_iff₀ hlog]
  unfold DMC.capacity
  refine csSup_le ⟨_, ProbDist.uniform, rfl⟩ ?_
  rintro _ ⟨P,rfl⟩
  rw [le_div_iff₀ hlog]
  have hMI : (channel hr half 2).mutualInfo P * log 2 =
      twoInfo (prior P) ((1-ρ)/2) :=
    pair_MI (p := (1-ρ)/2) (by linarith) (by linarith) P
  rw [hMI]
  exact le_sub_comm.mp (strict_gap (prior P) hp hl).2

theorem limitRate_strict {ρ : ℝ} (hr : ρ ∈ Interior) :
    limitRate ρ < revealed ρ := by
  obtain ⟨hp,hl⟩ := interior_gap hr
  linarith

run_cmd do
  for result in #[``interior_gap, ``limitRate_strict] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss
