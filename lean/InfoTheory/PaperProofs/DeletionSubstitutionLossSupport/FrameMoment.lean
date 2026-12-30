import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameCoupling
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
variable {h n b : ℕ} [NeZero h] {q T : ℝ} {u : Fin b → ℝ}
variable {Z : Word n → Positions b} {M : ℕ → Measure (Joined n b)}

theorem component_snd (hC : ∀ k ≤ n, CountBridge k T u Z (M k))
    (z : FrameState h n) :
    MeasurePreserving Prod.snd (bridgeComponent M z) (Profile.bridge T u) := by
  refine ⟨measurable_snd,?_⟩
  rw [bridgeComponent,Measure.map_map measurable_snd
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)]
  exact (hC _ (count_le _)).snd

theorem component_integral (hq : q ∈ Interior) (hC : ∀ k ≤ n, CountBridge k T u Z (M k))
    (z : FrameState h n) (f : FrameState h n → ℝ) :
    (∫ a, f (z.1,repair (count z.2) a.1.2) ∂bridgeComponent M z) =
      ∑ u, (sampleMasks hq n (count z.2)).pmf u * f (z.1,u) := by
  have hf : Measurable (fun a : FrameBridgeState h n b => f (z.1,repair (count z.2) a.1.2)) :=
    (measurable_of_finite (fun x : FrameState h n => f (z.1,repair (count z.2) x.2))).comp
      measurable_fst
  rw [bridgeComponent,integral_map ((measurable_const.prodMk measurable_fst).prodMk
    measurable_snd).aemeasurable hf.aestronglyMeasurable]
  exact ((hC _ (count_le _)).image hq (count_le _)).test (fun y => f (z.1,y))

theorem integral_bucket_finite (hq : q ∈ Interior)
    (hC : ∀ k ≤ n, CountBridge k T u Z (M k)) (z0 : FrameState h n)
    (hp : 0 < fiberMass (framePrior hq h n) frameLabel (frameLabel z0))
    (f : FrameState h n → ℝ) :
    (∫ a, f (bucketMap z0 a) ∂bucketMeasure hq M z0) =
      ∑ z, (fiberLaw (framePrior hq h n) frameLabel (frameLabel z0)).pmf z * f z :=
  (bucket_joint hq z0 hC hp).2.1.test f

theorem frame_observed_pos (hq : q ∈ Interior) (z : FrameState h n) :
    0 < fiberMass (framePrior hq h n) frameLabel (frameLabel z) := by
  apply lt_of_lt_of_le _ (mass_ge _ _ z)
  rw [framePrior_pmf]
  exact div_pos (masks_pos hq _) (Nat.cast_pos.mpr (NeZero.pos h))

end

run_cmd do
  for result in #[``component_snd, ``component_integral, ``integral_bucket_finite, ``frame_observed_pos] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
