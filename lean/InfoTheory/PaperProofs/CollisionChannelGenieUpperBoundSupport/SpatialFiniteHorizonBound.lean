import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialFiniteHorizonRestriction

/-! Drift and throughput from a finite-window realization of the count field. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

private theorem condExp_le_of_mapped_history
    {Ω Z H : Type*} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Z) [IsFiniteMeasure Q]
    (r : Ω → Z) (hr : Measurable r) (hmap : P.map r = Q)
    (history : Ω → H) (localHistory : Z → H)
    (hH : @Measurable Ω H mΩ ⊤ history) (hL : @Measurable Z H mZ ⊤ localHistory)
    (heH : history =ᵐ[P] localHistory ∘ r)
    (gain : Ω → ℝ) (localGain : Z → ℝ) (heG : gain =ᵐ[P] localGain ∘ r)
    (hint : Integrable localGain Q) (c : ℝ)
    (hle : Q[localGain | MeasurableSpace.comap localHistory ⊤] ≤ᵐ[Q] (fun _ => c)) :
    P[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[P] (fun _ => c) := by
  have hm : MeasurableSpace.comap history ⊤ ≤ mΩ := hH.comap_le
  have hm' : MeasurableSpace.comap localHistory ⊤ ≤ mZ := hL.comap_le
  have hintMap : Integrable localGain (P.map r) := by simpa only [hmap] using hint
  have hintG : Integrable gain P := (hintMap.comp_measurable hr).congr heG.symm
  have hs : StronglyMeasurable[MeasurableSpace.comap history ⊤]
      (P[gain | MeasurableSpace.comap history ⊤]) := stronglyMeasurable_condExp
  have hc : StronglyMeasurable[MeasurableSpace.comap history ⊤] (fun _ : Ω => c) :=
    stronglyMeasurable_const
  have htrim : P[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[P.trim hm] (fun _ => c) := by
    apply ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm hs) ((integrable_const c).trim hm hc)
    intro A hA _
    rw [← setIntegral_trim hm hs hA, ← setIntegral_trim hm hc hA,
      setIntegral_condExp hm hintG hA, setIntegral_const, smul_eq_mul]
    obtain ⟨B, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    let L := localHistory ⁻¹' B
    have hLComap : MeasurableSet[MeasurableSpace.comap localHistory ⊤] L :=
      MeasurableSpace.measurableSet_comap.mpr ⟨B, MeasurableSpace.measurableSet_top, rfl⟩
    have hLm : MeasurableSet L := hm' L hLComap
    have hE : history ⁻¹' B =ᵐ[P] r ⁻¹' L := heH.preimage B
    have hGI : (∫ ω in history ⁻¹' B, gain ω ∂P) = ∫ z in L, localGain z ∂Q := by
      rw [← hmap, setIntegral_map hLm hintMap.aestronglyMeasurable hr.aemeasurable,
        Measure.restrict_congr_set hE]
      exact integral_congr_ae (heG.filter_mono (ae_mono Measure.restrict_le_self))
    have hMass : P.real (history ⁻¹' B) = Q.real L := by
      rw [measureReal_def, measureReal_def, measure_congr hE, ← hmap, Measure.map_apply hr hLm]
    rw [hGI, hMass, ← setIntegral_condExp hm' hint hLComap]
    calc
      _ ≤ (∫ _ in L, c ∂Q) :=
        integral_mono_ae integrable_condExp.integrableOn (integrable_const c).integrableOn
          (hle.filter_mono (ae_mono Measure.restrict_le_self))
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  exact ae_le_of_ae_le_trim (hm := hm) htrim

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]

/-- The count field admits finite Poisson windows if its measurable
subregion counts can be realized simultaneously by a finite configuration
whose ordered law is the spatial Poisson law of that window. -/
def HasSpatialPoissonWindows (μ : Measure α) (P : Measure Ω)
    (count : Set α → Ω → ℕ) : Prop :=
  ∀ C : Set α, MeasurableSet C → μ C ≠ ∞ → μ C ≠ 0 →
    ∃ window : Ω → PoissonCellConfiguration α, Measurable window ∧
      P.map window = spatialPoissonCellLaw μ C ∧
      ∀ᵐ ω ∂P, ∀ A : Set α, MeasurableSet A → A ⊆ C →
        spatialPacketCount A (window ω) = count A ω

/-- A positive ordered window restriction of a finite Poisson configuration
has the finite-window law when both sides of the ambient split have positive
mass. -/
theorem spatialPacketCount_orderedRestrict_hasLaw (μ : Measure α) {U C : Set α}
    (hU : MeasurableSet U) (hC : MeasurableSet C) (hCU : C ⊆ U)
    (hUfin : μ U ≠ ∞) (hC₀ : μ C ≠ 0) (hR₀ : μ (U \ C) ≠ 0) :
    HasLaw (fun z => (poissonOrderedConfigurationSplit C z).1)
      (spatialPoissonCellLaw μ C) (spatialPoissonCellLaw μ U) := by
  have hrfin : μ (U \ C) ≠ ∞ := measure_ne_top_of_subset sdiff_subset hUfin
  letI : IsProbabilityMeasure (cond μ (U \ C)) := cond_isProbabilityMeasure_of_finite hR₀ hrfin
  letI : IsProbabilityMeasure (spatialPoissonCellLaw μ (U \ C)) := by
    change IsProbabilityMeasure (poissonConfigurationLaw (μ (U \ C)).toNNReal (cond μ (U \ C)))
    infer_instance
  have hs := poissonOrderedConfigurationSplit_measurable hC
  refine ⟨(measurable_fst.comp hs).aemeasurable, ?_⟩
  change (spatialPoissonCellLaw μ U).map (Prod.fst ∘ poissonOrderedConfigurationSplit C) = _
  rw [← Measure.map_map measurable_fst hs, spatial_poisson_ordered_split_map μ hU hC hCU hUfin hC₀ hR₀,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Transfer drift up to T and the terminal throughput bound from a
single padded finite-window law to an ambient count field. -/
theorem spatialGenieRun_bound_of_window
    (μ : Measure α) (P : Measure Ω) [IsProbabilityMeasure P] (count : Set α → Ω → ℕ)
    (hcount : ∀ A, MeasurableSet A → Measurable (count A))
    (policy : List (List GenieReveal) → Set α) (hpolicy : ∀ h, MeasurableSet (policy h))
    (T : ℕ) (C : Set α) (hC : MeasurableSet C) (hfin : μ C ≠ ∞)
    (hD : MeasurableSet (spatialFiniteHorizonRegion μ count policy T))
    (hDC : spatialFiniteHorizonRegion μ count policy T ⊆ C)
    (hpadding : μ (C \ spatialFiniteHorizonRegion μ count policy T) ≠ 0)
    (window : Ω → PoissonCellConfiguration α) (hw : Measurable window)
    (hmap : P.map window = spatialPoissonCellLaw μ C)
    (hwCount : ∀ᵐ ω ∂P, ∀ A : Set α, MeasurableSet A → A ⊆ C →
      spatialPacketCount A (window ω) = count A ω)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    let plan := spatialAdaptivePlan μ count policy
    let J := spatialGenieRunSuccesses plan
    let Ψ := spatialAdaptivePotential μ count policy c ψ₁ ψ₂
    (∀ t < T, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
      (∫ ω, J T ω ∂P) ≤ c * T - (∫ ω, Ψ T ω ∂P) ∧ (∫ ω, J T ω ∂P) ≤ c * T := by
  let D := spatialFiniteHorizonRegion μ count policy T
  let clipped := fun h => policy h ∩ D
  let Q := spatialPoissonCellLaw μ C
  have hmapQ : P.map window = Q := hmap
  let plan := spatialAdaptivePlan μ count policy
  let localPlan := spatialAdaptivePlan μ spatialPacketCount clipped
  let H := adaptiveCountScanHistory plan
  let L := adaptiveCountScanHistory localPlan
  let J := spatialGenieRunSuccesses plan
  let localJ := spatialGenieRunSuccesses localPlan
  let Ψ := spatialAdaptivePotential μ count policy c ψ₁ ψ₂
  let localΨ := spatialAdaptivePotential μ spatialPacketCount clipped c ψ₁ ψ₂
  have hclip (h : List (List GenieReveal)) : MeasurableSet (clipped h) := (hpolicy h).inter hD
  have hQmeas (t : ℕ) (h : List (List GenieReveal))
      (p : GenieCountPiece (PoissonCellConfiguration α) (Set α)) (hp : p ∈ (localPlan t h).pieces) :
      Measurable p.count := spatialAdaptivePlan_count_measurable μ clipped hclip t h p hp
  have hPmeas (t : ℕ) (h : List (List GenieReveal)) (p : GenieCountPiece Ω (Set α))
      (hp : p ∈ (plan t h).pieces) : Measurable p.count := by
    obtain ⟨piece, hpiece, rfl⟩ := List.mem_map.mp hp
    have hm := spatialSlotPieces_measurable μ (policy h) (spatialAdaptiveState μ policy h)
      (hpolicy h) (spatialAdaptiveState_measurable μ policy hpolicy h) piece hpiece
    exact hcount piece.hit hm.1
  have hC₀ : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
  letI : IsProbabilityMeasure (cond μ C) := cond_isProbabilityMeasure_of_finite hC₀ hfin
  letI : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (poissonConfigurationLaw (μ C).toNNReal (cond μ C))
    infer_instance
  obtain ⟨hd, hterminal, htbound⟩ := spatialGenieRun_drift_and_throughput μ C D hC hfin hDC
    hpadding clipped hclip (fun _ => inter_subset_right) c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ
    hF hG₁ hG₂ T
  have hreplay : ∀ᵐ ω ∂P, ∀ t ≤ T, H t ω = L t (window ω) ∧
      J t ω = localJ t (window ω) ∧ Ψ t ω = localΨ t (window ω) := by
    filter_upwards [hwCount] with ω hwc t ht
    obtain ⟨hh, _, hj, hψ, _⟩ :=
      spatialFiniteHorizon_restrict_replay μ count spatialPacketCount policy T C hDC hpolicy ω
        (window ω) hwc c ψ₁ ψ₂ t ht
    exact ⟨hh.symm, hj.symm, hψ.symm⟩
  have hJi (t : ℕ) : Integrable (localJ t) Q :=
    spatialGenieRunSuccesses_integrable Q localPlan hQmeas t
  have hΨi (t : ℕ) : Integrable (localΨ t) Q := by
    exact potential_integrable_of_history (L t) (adaptiveCountScanHistory_measurable localPlan hQmeas t)
      (adaptiveCountScan_reachable_histories_finite localPlan t)
      (fun h => spatialGeniePotentialState (fun A => (μ A).toNNReal) (spatialAdaptiveState μ clipped h))
      c ψ₁ ψ₂
  change (∀ t < T, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (H t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
    (∫ ω, J T ω ∂P) ≤ c * T - (∫ ω, Ψ T ω ∂P) ∧ (∫ ω, J T ω ∂P) ≤ c * T
  refine ⟨fun t ht => ?_, ?_⟩
  · have heH : H t =ᵐ[P] L t ∘ window := hreplay.mono fun ω hω => (hω t ht.le).1
    have heG : operationalSlotGain J Ψ t =ᵐ[P] operationalSlotGain localJ localΨ t ∘ window := by
      filter_upwards [hreplay] with ω hω
      obtain ⟨_, hj, hψ⟩ := hω t ht.le
      obtain ⟨_, hj', hψ'⟩ := hω (t + 1) (Nat.succ_le_of_lt ht)
      simp only [Function.comp_apply, operationalSlotGain, hj, hj', hψ, hψ']
    apply condExp_le_of_mapped_history P Q window hw hmap (H t) (L t)
      (adaptiveCountScanHistory_measurable plan hPmeas t)
      (adaptiveCountScanHistory_measurable localPlan hQmeas t) heH _ _ heG
      (((hJi (t + 1)).sub (hJi t)).add ((hΨi (t + 1)).sub (hΨi t))) c (hd t)
  · have hj : (∫ ω, J T ω ∂P) = ∫ z, localJ T z ∂Q := by
      have hint : Integrable (localJ T) (P.map window) := by simpa only [hmap] using hJi T
      rw [← hmapQ, integral_map hw.aemeasurable hint.aestronglyMeasurable]
      exact integral_congr_ae (hreplay.mono fun ω hω => (hω T le_rfl).2.1)
    have hψ : (∫ ω, Ψ T ω ∂P) = ∫ z, localΨ T z ∂Q := by
      have hint : Integrable (localΨ T) (P.map window) := by simpa only [hmap] using hΨi T
      rw [← hmapQ, integral_map hw.aemeasurable hint.aestronglyMeasurable]
      exact integral_congr_ae (hreplay.mono fun ω hω => (hω T le_rfl).2.2)
    rw [hj, hψ]
    exact ⟨hterminal, htbound⟩

/-- For each finite horizon, pointwise finite-mass queries and the finite
Poisson window laws suffice for conditional drift and throughput. -/
theorem spatialGenieRun_finiteHorizon_bound
    (μ : Measure α) [SigmaFinite μ] (hinfinite : μ (univ : Set α) = ∞)
    (P : Measure Ω) [IsProbabilityMeasure P] (count : Set α → Ω → ℕ)
    (hcount : ∀ A, MeasurableSet A → Measurable (count A))
    (hwindow : HasSpatialPoissonWindows μ P count)
    (policy : List (List GenieReveal) → Set α)
    (hpolicy : ∀ h, MeasurableSet (policy h)) (hfin : ∀ h, μ (policy h) ≠ ∞)
    (c β : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hψ₁ : ∀ x, 0 ≤ x → 0 ≤ ψ₁ x) (hψ₂ : ∀ x, 0 ≤ x → 0 ≤ ψ₂ x)
    (hψ : ∀ x : ℝ≥0, ψ₁ x ≤ c)
    (hF : ∀ x : ℝ≥0, 0 < (x : ℝ) → shadowSup β (freshT₀ ψ₂ x) (freshB c ψ₁ x) c ≤ 0)
    (hG₁ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gOneCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (hG₂ : ∀ a b : ℝ, 0 < a → 0 ≤ b → let abc := gTwoCertificate c β ψ₁ ψ₂ a b
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0)
    (T : ℕ) :
    let plan := spatialAdaptivePlan μ count policy
    let J := spatialGenieRunSuccesses plan
    let Ψ := spatialAdaptivePotential μ count policy c ψ₁ ψ₂
    (∀ t < T, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
      (∫ ω, J T ω ∂P) ≤ c * T - (∫ ω, Ψ T ω ∂P) ∧ (∫ ω, J T ω ∂P) ≤ c * T := by
  obtain ⟨hD, _, C, hC, hCfin, hDC, hpadding⟩ :=
    spatialFiniteHorizon_exists_padded_window μ hinfinite count policy T hpolicy hfin
  have hCne : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
  obtain ⟨window, hw, hmap, hwCount⟩ := hwindow C hC hCfin hCne
  exact spatialGenieRun_bound_of_window μ P count hcount policy hpolicy T C hC hCfin hD hDC
    hpadding window hw hmap hwCount c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂

open Lean Elab Command in
run_cmd do
  for n in [``spatialPacketCount_orderedRestrict_hasLaw, ``spatialGenieRun_bound_of_window, ``spatialGenieRun_finiteHorizon_bound] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
