import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.RealizeAtoms
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameUpper
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real Filter Topology
open Profile (cells width atomLaw)
noncomputable section

def frameSlack (T : ℝ) :=
  (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*T^2)) + √T/T^2

def ProfileFrames : Prop :=
  ∀ (p : Path) (T : ℕ), 2 ≤ T →
    ∀ {ι : Type} [Fintype ι] (P : ProbDist ι) (a : ι → Profile.Space (cells T) (width T)),
      realizable p T (roundMesh T) (Profile.cost T (atomLaw P a)/T + frameSlack T)

theorem profile_frames_upper (h : ProfileFrames) (p : Path) (T : ℕ) (hT : 2 ≤ T)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, loss p n ≤ Profile.value T +
      (log (2*exp 1*(4+2*√T/roundMesh T))/T +
        (roundMesh T + 2*√(cell T))*(1/lag T + 1/(2*(T:ℝ)^2)) + √T/(T:ℝ)^2) + ε := by
  obtain ⟨ν,hν,hu⟩ := Profile.finite_prior hT (half_pos he)
  obtain ⟨ι,_,P,a,rfl⟩ := Profile.realize_atoms hν
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hη : 0 < roundMesh T := by unfold roundMesh lag; positivity
  filter_upwards [frame_upper p ht hη (h p T hT P a) (half_pos he)] with j hj
  unfold frameSlack at hj
  linarith

end

run_cmd do
  for result in #[``profile_frames_upper] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
