import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyPenalty
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FamilyRank
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.EncoderEnergy
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
open InfoTheory Real
noncomputable section

open Profile (Space cells width starts grid_size width_eq)
open Translation (SingleFrames SingleFrame singleAlignment frameSlack)
open Bridge
open Filter Topology

theorem width_positive {T : ℕ} (hT : 2 ≤ T) : 1 ≤ width T := by
  have he := width_eq hT
  have hw : 2 ≤ T^26 := le_trans hT (Nat.le_self_pow (by decide : 26 ≠ 0) _)
  omega

theorem grid_penalty {T : ℕ} (hT : 2 ≤ T) :
    (roundMesh T + 2*√(cell T))*((T:ℝ)/lag T + T/(2*(T:ℝ)^2)) +
      √(T:ℝ)*T/(T:ℝ)^2 = (T:ℝ)*frameSlack T := by
  unfold frameSlack
  ring

theorem single_frames : SingleFrames := by
  intro p T hT A
  letI : NeZero (cells T) := ⟨pow_ne_zero _ (by omega)⟩
  have hpos : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ : 0 < cell T := by unfold cell; positivity
  have hs : 0 < lag T := by unfold lag; positivity
  have hη : 0 < roundMesh T := by unfold roundMesh; positivity
  obtain ⟨ht,hB⟩ := grid_size hT
  refine ⟨family p T (lag T) A, family_rank p hpos hδ hs ht hB A,?_⟩
  intro ε he
  filter_upwards [family_energy p hpos hδ hs ht A he,
    family_penalty p hpos hδ hs ht hB (width_positive hT) hη A he]
    with j hj hk hr hq
  refine ⟨hj hr hq, Translation.bridgeGuess hr hq id,?_⟩
  unfold singleAlignment Profile.starts
  have hk' := hk hr hq
  unfold knotTime at hk'
  exact hk'.trans (by linarith only [grid_penalty hT])

end

run_cmd do
  for result in #[``width_positive, ``grid_penalty, ``single_frames] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Tiling
