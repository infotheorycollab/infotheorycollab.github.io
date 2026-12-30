import InfoTheory.PaperProofs.CollisionChannelGenieUpperBoundSupport.SpatialFiniteHorizonBound

/-! Finite Poisson configurations realized on window-specific extensions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory

namespace InfoTheory.PaperProofs.CollisionChannelGenieUpperBound

noncomputable section

variable {α Ω Z : Type*} [MeasurableSpace α] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]

/-- The original field and each ordered finite Poisson window may be coupled
on a window-specific sample space. The projection recovers the original field
law and the configuration agrees there on all measurable subregion counts. -/
def HasSpatialPoissonWindowExtensions (μ : Measure α) (P : Measure Ω)
    (count : Set α → Ω → ℕ) (Ξ : Set α → Type*) [∀ C, MeasurableSpace (Ξ C)] : Prop :=
  ∀ C : Set α, MeasurableSet C → μ C ≠ ∞ → μ C ≠ 0 →
    ∃ (R : Measure (Ξ C)) (π : Ξ C → Ω) (window : Ξ C → PoissonCellConfiguration α),
      Measurable π ∧ R.map π = P ∧ Measurable window ∧
      R.map window = spatialPoissonCellLaw μ C ∧
      ∀ᵐ z ∂R, ∀ A : Set α, MeasurableSet A → A ⊆ C →
        spatialPacketCount A (window z) = count A (π z)

private theorem condExp_le_of_extension {H : Type*}
    (P : Measure Ω) [IsFiniteMeasure P] (R : Measure Z) [IsFiniteMeasure R]
    (π : Z → Ω) (hπ : Measurable π) (hmap : R.map π = P)
    (history : Ω → H) (hH : @Measurable Ω H mΩ ⊤ history)
    (gain : Ω → ℝ) (hint : Integrable gain P) (c : ℝ)
    (hle : R[gain ∘ π | MeasurableSpace.comap (history ∘ π) ⊤] ≤ᵐ[R] (fun _ => c)) :
    P[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[P] (fun _ => c) := by
  have hm : MeasurableSpace.comap history ⊤ ≤ mΩ := hH.comap_le
  have hm' : MeasurableSpace.comap (history ∘ π) ⊤ ≤ mZ := (hH.comp hπ).comap_le
  have hintMap : Integrable gain (R.map π) := by simpa only [hmap] using hint
  have hintR : Integrable (gain ∘ π) R := hintMap.comp_measurable hπ
  have hs : StronglyMeasurable[MeasurableSpace.comap history ⊤]
      (P[gain | MeasurableSpace.comap history ⊤]) := stronglyMeasurable_condExp
  have hc : StronglyMeasurable[MeasurableSpace.comap history ⊤] (fun _ : Ω => c) :=
    stronglyMeasurable_const
  have htrim : P[gain | MeasurableSpace.comap history ⊤] ≤ᵐ[P.trim hm] (fun _ => c) := by
    apply ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm hs) ((integrable_const c).trim hm hc)
    intro A hA _
    rw [← setIntegral_trim hm hs hA, ← setIntegral_trim hm hc hA,
      setIntegral_condExp hm hint hA, setIntegral_const, smul_eq_mul]
    have hA' : MeasurableSet[MeasurableSpace.comap (history ∘ π) ⊤] (π ⁻¹' A) := by
      obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
      exact MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩
    have hGI : (∫ ω in A, gain ω ∂P) = ∫ z in π ⁻¹' A, (gain ∘ π) z ∂R := by
      rw [← hmap, setIntegral_map (hm A hA) hintMap.aestronglyMeasurable hπ.aemeasurable]
      rfl
    have hMass : P.real A = R.real (π ⁻¹' A) := by
      rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hπ (hm A hA)]
    rw [hGI, hMass, ← setIntegral_condExp hm' hintR hA']
    calc
      _ ≤ (∫ _ in π ⁻¹' A, c ∂R) :=
        integral_mono_ae integrable_condExp.integrableOn (integrable_const c).integrableOn
          (hle.filter_mono (ae_mono Measure.restrict_le_self))
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  exact ae_le_of_ae_le_trim (hm := hm) htrim

private theorem spatialSlot_report_comp (μ : Measure α) (count : Set α → Ω → ℕ) (π : Z → Ω)
    (A : Set α) (cells : List (SpatialGenieCell α)) (z : Z) :
    (spatialSlotCountPlan μ (fun S => count S ∘ π) A cells).report z =
      (spatialSlotCountPlan μ count A cells).report (π z) := by
  change genieCountTrace z ⟨0, none⟩ ((spatialSlotPieces μ A cells).map fun p =>
    p.toCount (fun S => count S ∘ π)) =
    genieCountTrace (π z) ⟨0, none⟩ ((spatialSlotPieces μ A cells).map fun p => p.toCount count)
  generalize spatialSlotPieces μ A cells = ps
  generalize (⟨0, none⟩ : GenieScanOutcome (Set α)) = s
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [genieCountTrace, List.map_cons, SpatialGeniePiece.toCount, Function.comp_apply]
    split
    · rfl
    · exact congrArg (List.cons _) (ih _)

private theorem adaptiveSpatialHistory_comp (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (π : Z → Ω) (t : ℕ) (z : Z) :
    adaptiveCountScanHistory (spatialAdaptivePlan μ (fun S => count S ∘ π) policy) t z =
      adaptiveCountScanHistory (spatialAdaptivePlan μ count policy) t (π z) := by
  let plan := spatialAdaptivePlan μ count policy
  let extPlan := spatialAdaptivePlan μ (fun S => count S ∘ π) policy
  induction t with
  | zero => rfl
  | succ t ih =>
    change (extPlan t (adaptiveCountScanHistory extPlan t z)).report z ::
      adaptiveCountScanHistory extPlan t z =
      (plan t (adaptiveCountScanHistory plan t (π z))).report (π z) ::
        adaptiveCountScanHistory plan t (π z)
    rw [ih, List.cons.injEq]
    exact ⟨spatialSlot_report_comp μ count π _ _ z, rfl⟩

private theorem adaptiveSpatialSuccesses_comp (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (π : Z → Ω) (t : ℕ) (z : Z) :
    spatialGenieRunSuccesses (spatialAdaptivePlan μ (fun S => count S ∘ π) policy) t z =
      spatialGenieRunSuccesses (spatialAdaptivePlan μ count policy) t (π z) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [spatialGenieRunSuccesses, ih, adaptiveSpatialHistory_comp μ count policy π]
    rw [show (spatialAdaptivePlan μ (fun S => count S ∘ π) policy t _).report z =
      (spatialAdaptivePlan μ count policy t _).report (π z) from spatialSlot_report_comp μ count π _ _ z]

private theorem spatialFiniteHorizonRegion_comp_subset (μ : Measure α) (count : Set α → Ω → ℕ)
    (policy : List (List GenieReveal) → Set α) (π : Z → Ω) (T : ℕ) :
    spatialFiniteHorizonRegion μ (fun S => count S ∘ π) policy T ⊆
      spatialFiniteHorizonRegion μ count policy T := by
  let H := adaptiveCountScanHistory (spatialAdaptivePlan μ count policy)
  let H' := adaptiveCountScanHistory (spatialAdaptivePlan μ (fun S => count S ∘ π) policy)
  intro x hx
  obtain ⟨A, hx⟩ := mem_iUnion.mp hx
  obtain ⟨hA, hxA⟩ := mem_iUnion.mp hx
  obtain ⟨t, ht, z, htest⟩ := (mem_reachableTestRegions H' (fun _ h => [policy h]) T A).mp hA
  obtain rfl := List.mem_singleton.mp htest
  have he : policy (H' t z) = policy (H t (π z)) :=
    congrArg policy (adaptiveSpatialHistory_comp μ count policy π t z)
  exact spatialFiniteHorizon_query_subset μ count policy T t ht (π z) (he ▸ hxA)

/-- Arbitrary measurable finite-mass genie queries obey global conditional
drift and every finite-horizon terminal bound when each finite Poisson
configuration can be realized on its own probability extension. -/
theorem spatialGenieRun_bound_of_windowExtensions
    (μ : Measure α) [SigmaFinite μ] (hinfinite : μ (univ : Set α) = ∞)
    (P : Measure Ω) [IsProbabilityMeasure P] (count : Set α → Ω → ℕ)
    (hcount : ∀ A, MeasurableSet A → Measurable (count A))
    (Ξ : Set α → Type*) [∀ C, MeasurableSpace (Ξ C)]
    (hwindow : HasSpatialPoissonWindowExtensions μ P count Ξ)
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
      0 ≤ abc.2.1 ∧ shadowSup β abc.1 abc.2.1 abc.2.2 ≤ 0) :
    let plan := spatialAdaptivePlan μ count policy
    let J := spatialGenieRunSuccesses plan
    let Ψ := spatialAdaptivePotential μ count policy c ψ₁ ψ₂
    (∀ t, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (adaptiveCountScanHistory plan t) ⊤]
      ≤ᵐ[P] (fun _ => c)) ∧
      ∀ T, (∫ ω, J T ω ∂P) ≤ c * T - (∫ ω, Ψ T ω ∂P) ∧ (∫ ω, J T ω ∂P) ≤ c * T := by
  let plan := spatialAdaptivePlan μ count policy
  let H := adaptiveCountScanHistory plan
  let J := spatialGenieRunSuccesses plan
  let Ψ := spatialAdaptivePotential μ count policy c ψ₁ ψ₂
  have hPmeas (t : ℕ) (h : List (List GenieReveal)) (piece : GenieCountPiece Ω (Set α))
      (hp : piece ∈ (plan t h).pieces) : Measurable piece.count := by
    obtain ⟨p, hpiece, rfl⟩ := List.mem_map.mp hp
    have hm := spatialSlotPieces_measurable μ (policy h) (spatialAdaptiveState μ policy h)
      (hpolicy h) (spatialAdaptiveState_measurable μ policy hpolicy h) p hpiece
    exact hcount p.hit hm.1
  have hHm (t : ℕ) : @Measurable Ω (List (List GenieReveal)) mΩ ⊤ (H t) :=
    adaptiveCountScanHistory_measurable plan hPmeas t
  have hJi (t : ℕ) : Integrable (J t) P :=
    spatialGenieRunSuccesses_integrable P plan hPmeas t
  have hΨi (t : ℕ) : Integrable (Ψ t) P :=
    potential_integrable_of_history (H t) (hHm t)
      (adaptiveCountScan_reachable_histories_finite plan t)
      (fun h => spatialGeniePotentialState (fun A => (μ A).toNNReal) (spatialAdaptiveState μ policy h))
      c ψ₁ ψ₂
  have hT (T : ℕ) :
      (∀ t < T, P[operationalSlotGain J Ψ t | MeasurableSpace.comap (H t) ⊤] ≤ᵐ[P] (fun _ => c)) ∧
      (∫ ω, J T ω ∂P) ≤ c * T - (∫ ω, Ψ T ω ∂P) ∧ (∫ ω, J T ω ∂P) ≤ c * T := by
    let D := spatialFiniteHorizonRegion μ count policy T
    obtain ⟨_, _, C, hC, hCfin, hDC, hpadding⟩ :=
      spatialFiniteHorizon_exists_padded_window μ hinfinite count policy T hpolicy hfin
    have hC₀ : μ C ≠ 0 := fun hz => hpadding (measure_mono_null sdiff_subset hz)
    obtain ⟨R, π, window, hπ, hmap, hw, hwmap, hwcount⟩ := hwindow C hC hCfin hC₀
    let extCount := fun S => count S ∘ π
    let extD := spatialFiniteHorizonRegion μ extCount policy T
    let extPlan := spatialAdaptivePlan μ extCount policy
    let extH := adaptiveCountScanHistory extPlan
    let extJ := spatialGenieRunSuccesses extPlan
    let extΨ := spatialAdaptivePotential μ extCount policy c ψ₁ ψ₂
    haveI : IsProbabilityMeasure (R.map π) := by rw [hmap]; infer_instance
    haveI : IsProbabilityMeasure R := Measure.isProbabilityMeasure_of_map hπ.aemeasurable
    have hextD : extD ⊆ D := spatialFiniteHorizonRegion_comp_subset μ count policy π T
    have hextDmeas : MeasurableSet extD :=
      (spatialFiniteHorizonRegion_measurable_finite μ extCount policy T hpolicy hfin).1
    have hextPadding : μ (C \ extD) ≠ 0 := by
      intro hz
      apply hpadding
      exact measure_mono_null (sdiff_subset_sdiff_right hextD) hz
    obtain ⟨hdrift, hterm, hbound⟩ :=
      spatialGenieRun_bound_of_window μ R extCount (fun A hA => (hcount A hA).comp hπ)
        policy hpolicy T C hC hCfin hextDmeas (hextD.trans hDC) hextPadding
        window hw hwmap hwcount c β ψ₁ ψ₂ hc hc₁ hβ hβ₁ hψ₁ hψ₂ hψ hF hG₁ hG₂
    have heH (t : ℕ) : extH t = H t ∘ π :=
      funext (adaptiveSpatialHistory_comp μ count policy π t)
    have heJ (t : ℕ) : extJ t = J t ∘ π :=
      funext (adaptiveSpatialSuccesses_comp μ count policy π t)
    have heΨ (t : ℕ) : extΨ t = Ψ t ∘ π := by
      funext z
      unfold extΨ Ψ spatialAdaptivePotential
      rw [adaptiveSpatialHistory_comp μ count policy π t z]
      rfl
    refine ⟨fun t ht => ?_, ?_⟩
    · have hG : operationalSlotGain extJ extΨ t = operationalSlotGain J Ψ t ∘ π := by
        funext z
        simp only [operationalSlotGain, heJ, heΨ, Function.comp_apply]
      have hext : R[operationalSlotGain extJ extΨ t | MeasurableSpace.comap (extH t) ⊤]
          ≤ᵐ[R] (fun _ => c) := hdrift t ht
      rw [heH, hG] at hext
      exact condExp_le_of_extension P R π hπ hmap (H t) (hHm t) _
        (((hJi (t + 1)).sub (hJi t)).add ((hΨi (t + 1)).sub (hΨi t))) c hext
    · have hiJ : (∫ z, extJ T z ∂R) = ∫ ω, J T ω ∂P := by
        rw [heJ, ← hmap, integral_map hπ.aemeasurable]
        · rfl
        · simpa only [hmap] using (hJi T).aestronglyMeasurable
      have hiΨ : (∫ z, extΨ T z ∂R) = ∫ ω, Ψ T ω ∂P := by
        rw [heΨ, ← hmap, integral_map hπ.aemeasurable]
        · rfl
        · simpa only [hmap] using (hΨi T).aestronglyMeasurable
      change (∫ z, extJ T z ∂R) ≤ c * T - (∫ z, extΨ T z ∂R) at hterm
      change (∫ z, extJ T z ∂R) ≤ c * T at hbound
      rw [hiJ, hiΨ] at hterm
      rw [hiJ] at hbound
      exact ⟨hterm, hbound⟩
  exact ⟨fun t => (hT (t + 1)).1 t (Nat.lt_succ_self t), fun T => (hT T).2⟩

open Lean Elab Command in
run_cmd do
  let n := ``spatialGenieRun_bound_of_windowExtensions
  let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless extra.isEmpty do
    throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.CollisionChannelGenieUpperBound
