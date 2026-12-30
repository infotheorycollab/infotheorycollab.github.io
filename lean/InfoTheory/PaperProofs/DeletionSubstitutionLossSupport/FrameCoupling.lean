import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.FrameMix
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
open InfoTheory Real
noncomputable section

open MeasureTheory
open Bridge Empirical
variable {h n b : ℕ} [NeZero h] {q T : ℝ} {u : Fin b → ℝ}
variable {Z : Word n → Positions b} {M : ℕ → Measure (Joined n b)}

def inBucket (z0 z : FrameState h n) (u : Word n) : FrameState h n :=
  if frameLabel z = frameLabel z0 then (z.1,repair (count z.2) u) else z0

theorem bucket_label (z0 z : FrameState h n) (u : Word n) :
    frameLabel (inBucket z0 z u) = frameLabel z0 := by
  unfold inBucket
  split
  · rename_i hz
    simpa [frameLabel,repair_count (count_le z.2)] using hz
  · rfl

abbrev FrameBridgeState (h n b : ℕ) := FrameState h n × Positions b

def bucketMap (z0 : FrameState h n) (v : FrameBridgeState h n b) :=
  inBucket z0 v.1 v.1.2

def bridgeComponent (M : ℕ → Measure (Joined n b)) (z : FrameState h n) :
    Measure (FrameBridgeState h n b) :=
  (M (count z.2)).map (fun a => ((z.1,a.1),a.2))

def bucketMeasure (hq : q ∈ Interior) (M : ℕ → Measure (Joined n b)) (z0 : FrameState h n) :=
  finiteMix (fiberLaw (framePrior hq h n) frameLabel (frameLabel z0)) (bridgeComponent M)

theorem bucket_joint (hq : q ∈ Interior) (z0 : FrameState h n)
    (hC : ∀ k ≤ n, CountBridge k T u Z (M k))
    (hpos : 0 < fiberMass (framePrior hq h n) frameLabel (frameLabel z0)) :
    IsProbabilityMeasure (bucketMeasure hq M z0) ∧
    FiniteImage (bucketMeasure hq M z0)
      (fiberLaw (framePrior hq h n) frameLabel (frameLabel z0)) (bucketMap z0) ∧
    MeasurePreserving Prod.snd (bucketMeasure hq M z0) (Profile.bridge T u) := by
  classical
  let L := fiberLaw (framePrior hq h n) frameLabel (frameLabel z0)
  let K := bridgeComponent (h := h) M
  have hm (z : FrameState h n) : Measurable (fun a : Joined n b => ((z.1,a.1),a.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  letI (z : FrameState h n) : IsProbabilityMeasure (M (count z.2)) :=
    (hC _ (count_le _)).prob
  letI (z : FrameState h n) : IsProbabilityMeasure (K z) :=
    (Measure.isProbabilityMeasure_map_iff (hm z).aemeasurable).mpr inferInstance
  have hb : Measurable (bucketMap z0 : FrameBridgeState h n b → FrameState h n) :=
    (measurable_of_finite (fun z : FrameState h n => inBucket z0 z z.2)).comp measurable_fst
  refine ⟨mix_probability L K (fun _ => inferInstance), ⟨hb,?_⟩, ⟨measurable_snd,?_⟩⟩
  · intro f
    have hi (z) : Integrable (f ∘ bucketMap z0) (K z) := by
      obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun a => ‖f a‖)
      exact (integrable_const B).mono' ((measurable_of_finite f).comp hb).aestronglyMeasurable
        (Filter.Eventually.of_forall fun a => hB ⟨bucketMap z0 a,rfl⟩)
    change (∫ a, (f ∘ bucketMap z0) a ∂finiteMix L K) = _
    rw [mix_integral L K hi]
    rw [← frameResample_average hq _ hpos f]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases he : frameLabel z = frameLabel z0
    · rw [show K z = bridgeComponent M z from rfl,bridgeComponent,integral_map (hm z).aemeasurable (hi z).aestronglyMeasurable]
      congr 1
      have hx := ((hC _ (count_le z.2)).image hq (count_le z.2)).test (fun y => f (z.1,y))
      refine Eq.trans (integral_congr_ae ?_)
        (hx.trans ((repair_mean hq (count_le z.2) (fun y => f (z.1,y))).symm))
      filter_upwards [(hC _ (count_le z.2)).repaired (count_le z.2)] with a ha
      have hcount : count a.1 = count z.2 := by
        rw [← congrArg count ha,repair_count (count_le z.2)]
      have hlabel : frameLabel (z.1,a.1) = frameLabel z0 := by
        simpa [frameLabel,hcount] using he
      simp only [bucketMap,inBucket,if_pos hlabel,Function.comp_def,hcount]

    · have h := fiber_weight (framePrior hq h n) frameLabel (frameLabel z0) z
      rw [if_neg he] at h
      change fiberMass _ _ _ * L.pmf z = 0 at h
      rw [(mul_eq_zero.mp h).resolve_left hpos.ne',zero_mul,zero_mul]
  change (finiteMix L K).map Prod.snd = _
  rw [mix_map L K measurable_snd]
  ext s hs
  rw [finiteMix_apply L _ hs]
  have he (z : FrameState h n) : (K z).map Prod.snd = Profile.bridge T u := by
    unfold K bridgeComponent
    rw [Measure.map_map measurable_snd (hm z)]
    exact (hC _ (count_le z.2)).snd
  simp_rw [he,← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => L.nonneg i),
    L.sum_one,ENNReal.ofReal_one,one_mul]

end

run_cmd do
  for result in #[``bucket_label, ``bucket_joint] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Translation
