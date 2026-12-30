import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameMoment
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge
variable {h n b : ℕ} [NeZero h] {q T : ℝ} {u : Fin b → ℝ}
variable {Z : Word n → Positions b} {M : ℕ → Measure (Joined n b)}

theorem bucket_average (hq : q ∈ Interior) (hC : ∀ k ≤ n, CountBridge k T u Z (M k))
    (f : FrameBridgeState h n b → ℝ)
    (hi : ∀ z0 z, Integrable (fun a => f (bucketMap z0 a,a.2)) (bridgeComponent M z))
    (hj : ∀ z : FrameState h n, Integrable (fun a : Joined n b => f ((z.1,repair (count z.2) a.1),a.2)) (M (count z.2))) :
    (∑ z0, (framePrior hq h n).pmf z0 *
      ∫ a, f (bucketMap z0 a,a.2) ∂bucketMeasure hq M z0) =
      ∑ z, (framePrior hq h n).pmf z *
        ∫ a, f ((z.1,repair (count z.2) a.1),a.2) ∂M (count z.2) := by
  classical
  let L := framePrior hq h n
  let F (z : FrameState h n) := ∫ a, f ((z.1,repair (count z.2) a.1),a.2) ∂M (count z.2)
  have he (z0 : FrameState h n) :
      (∫ a, f (bucketMap z0 a,a.2) ∂bucketMeasure hq M z0) =
        ∑ z, (fiberLaw L frameLabel (frameLabel z0)).pmf z * F z := by
    rw [bucketMeasure,mix_integral _ _ (hi z0)]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hp := frame_observed_pos hq z0
    by_cases hz : frameLabel z = frameLabel z0
    · have hm : Measurable (fun a : Joined n b => ((z.1,a.1),a.2)) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      rw [bridgeComponent,integral_map hm.aemeasurable (hi z0 z).aestronglyMeasurable]
      congr 1
      apply integral_congr_ae
      filter_upwards [(hC _ (count_le z.2)).repaired (count_le z.2)] with a ha
      have hcount : count a.1 = count z.2 := by
        rw [← congrArg count ha,repair_count (count_le z.2)]
      have hlabel : frameLabel (z.1,a.1) = frameLabel z0 := by
        simpa [frameLabel,hcount] using hz
      simp only [bucketMap,inBucket,if_pos hlabel,hcount]
    · have ha := fiber_weight L frameLabel (frameLabel z0) z
      rw [if_neg hz] at ha
      rw [(mul_eq_zero.mp ha).resolve_left hp.ne',zero_mul,zero_mul]
  simp_rw [he]
  have h := fiber_average L frameLabel (fun _ z => F z)
  exact h

end

run_cmd do
  for result in #[``bucket_average] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
