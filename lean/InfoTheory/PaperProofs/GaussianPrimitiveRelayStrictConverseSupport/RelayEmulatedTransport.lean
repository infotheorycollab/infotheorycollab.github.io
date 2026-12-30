import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedReference
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationDensity
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInnovationTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeCoupledMean
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryStateStatistics
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticObservation

/-! Affine standardization and conditional transport for the synthetic output. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Drawing the translated Gaussian with variance `v` is equivalent to adding
the mean to a scaled standard Gaussian draw. -/
theorem gaussianProbeKernel_map_gam {F : Type*} [MeasurableSpace F] {n : ℕ}
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) (f : F) :
    gaussianProbeKernel m v f = (gam n 1).map (fun g => m f + Real.sqrt v • g) := by
  refine Measure.ext_of_lintegral _ fun a ha => ?_
  have h : Measurable (fun g : V n => m f + Real.sqrt v • g) :=
    measurable_const.add ((measurable_const (a := Real.sqrt v)).smul measurable_id)
  rw [gaussianProbeKernel_lintegral hm v f ha, lintegral_map ha h]
  exact (lintegral_gam_shift_scale (m f) hv ha).symm

/-- Appending a physical independent Gaussian to an arbitrary sample has the
same joint law as appending the translated conditional Gaussian kernel. -/
theorem gaussianProbeKernel_fresh_extension {Ω F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace F] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → F} (hX : Measurable X)
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    ((μ.prod (gam n 1)).map (fun p => (X p.1, m (X p.1) + Real.sqrt v • p.2))) =
      (μ.map X) ⊗ₘ gaussianProbeKernel m v := by
  let T (p : Ω × V n) := (X p.1, m (X p.1) + Real.sqrt v • p.2)
  have hT : Measurable T := (hX.comp measurable_fst).prodMk
    ((hm.comp (hX.comp measurable_fst)).add ((measurable_const (a := Real.sqrt v)).smul measurable_snd))
  haveI : IsMarkovKernel (gaussianProbeKernel m v) := gaussianProbeKernel_isMarkov hm hv
  haveI : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  change (∫⁻ p, L p ∂((μ.prod (gam n 1)).map T)) = _
  have hLT : Measurable (fun p : Ω × V n => L (T p)) := hL.comp hT
  rw [lintegral_map hL hT, lintegral_prod _ hLT.aemeasurable,
    Measure.lintegral_compProd hL, lintegral_map hL.lintegral_kernel_prod_right' hX]
  refine lintegral_congr fun z => ?_
  have hF : Measurable (fun g : V n => m (X z) + Real.sqrt v • g) :=
    measurable_const.add ((measurable_const (a := Real.sqrt v)).smul measurable_id)
  have hLz : Measurable (fun b : V n => L (X z, b)) := hL.comp measurable_prodMk_left
  rw [gaussianProbeKernel_map_gam hm hv, lintegral_map hLz hF] <;> rfl

/-- Standardizing a vector relative to its state-dependent Gaussian center is
an invertible measurable operation and leaves the state unchanged. -/
noncomputable def relayGaussianStandardize {F : Type*} [MeasurableSpace F] {n : ℕ}
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) : F × V n ≃ᵐ F × V n where
  toFun p := (p.1, (Real.sqrt v)⁻¹ • (p.2 - m p.1))
  invFun p := (p.1, m p.1 + Real.sqrt v • p.2)
  left_inv p := by
    have hv' : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    change (p.1, m p.1 + Real.sqrt v • ((Real.sqrt v)⁻¹ • (p.2 - m p.1))) = p
    rw [smul_smul, mul_inv_cancel₀ hv', one_smul]
    congr 1
    abel
  right_inv p := by
    have hv' : Real.sqrt v ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    change (p.1, (Real.sqrt v)⁻¹ • (m p.1 + Real.sqrt v • p.2 - m p.1)) = p
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hv', one_smul]
  measurable_toFun := measurable_fst.prodMk
    ((measurable_const (a := (Real.sqrt v)⁻¹)).smul (measurable_snd.sub (hm.comp measurable_fst)))
  measurable_invFun := measurable_fst.prodMk
    ((hm.comp measurable_fst).add ((measurable_const (a := Real.sqrt v)).smul measurable_snd))

/-- State-dependent standardization maps a conditional draw to the standardized
kernel. -/
theorem relayGaussianStandardize_compProd {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    let e := relayGaussianStandardize hm hv
    let κ' := (Kernel.id ×ₖ κ).map (Prod.snd ∘ e)
    (ρ ⊗ₘ κ).map e = ρ ⊗ₘ κ' := by
  let e := relayGaussianStandardize hm hv
  let κ' := (Kernel.id ×ₖ κ).map (Prod.snd ∘ e)
  have he : Measurable (Prod.snd ∘ e) := measurable_snd.comp e.measurable
  haveI : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ he
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLE : Measurable (fun p : F × V n => L (e p)) := hL.comp e.measurable
  rw [lintegral_map hL e.measurable, Measure.lintegral_compProd hLE,
    Measure.lintegral_compProd hL]
  refine lintegral_congr fun f => ?_
  have hL' : Measurable (fun z => L (f, z)) := hL.comp measurable_prodMk_left
  change (∫⁻ z, L (e (f, z)) ∂(κ f)) = ∫⁻ z, L (f, z) ∂(κ' f)
  rw [Kernel.map_apply _ he, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map he measurable_prodMk_left, lintegral_map hL' (he.comp measurable_prodMk_left)] <;> rfl

/-- With a Gaussian conditional input law, standardization produces a fresh
standard Gaussian independent of the state. -/
theorem relayGaussianStandardize_reference {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    ((ρ ⊗ₘ gaussianProbeKernel m v).map (relayGaussianStandardize hm hv)) = ρ.prod (gam n 1) := by
  let e := relayGaussianStandardize hm hv
  let κ := gaussianProbeKernel m v
  let ψ := Prod.snd ∘ e
  have hψ : Measurable ψ := measurable_snd.comp e.measurable
  haveI : IsMarkovKernel κ := gaussianProbeKernel_isMarkov hm hv
  have hKernel : (Kernel.id ×ₖ κ).map ψ = Kernel.const F (gam n 1) := by
    refine Kernel.ext fun f => ?_
    have hF : Measurable (fun z : V n => m f + Real.sqrt v • z) :=
      measurable_const.add ((measurable_const (a := Real.sqrt v)).smul measurable_id)
    rw [Kernel.map_apply _ hψ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hψ measurable_prodMk_left, gaussianProbeKernel_map_gam hm hv,
      Measure.map_map (hψ.comp measurable_prodMk_left) hF, Kernel.const_apply]
    have hInv : (ψ ∘ (fun z => (f, z))) ∘ (fun z => m f + Real.sqrt v • z) = id := by
      funext z
      exact congrArg Prod.snd (e.apply_symm_apply (f, z))
    rw [hInv, Measure.map_id]
  change (ρ ⊗ₘ κ).map e = _
  rw [relayGaussianStandardize_compProd ρ κ hm hv, hKernel, Measure.compProd_const]

set_option maxHeartbeats 550000 in
/-- Conditional Talagrand on standardized innovations produces a fresh draw and
an integrable noise-unit coupling cost controlled by the synthetic marginal KL. -/
theorem relayEmulated_standardized_transport {F : Type} [MeasurableSpace F] {n : ℕ}
    (hCT : ConditionalGaussianT2) (ρ : Measure F) [IsProbabilityMeasure ρ]
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hAc : ∀ f, κ f ≪ gaussianProbeKernel m v f)
    (hFin : klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel m v) ≠ ⊤) :
    let e := relayGaussianStandardize hm hv
    let P := (ρ ⊗ₘ κ).map e
    ∃ (η : Kernel (F × V n) (V n)) (_ : IsMarkovKernel η),
      ((P ⊗ₘ η).map (fun p => (p.1.1, p.2))) = ρ.prod (gam n 1) ∧
      Integrable (fun p => nsq (p.1.2 - p.2)) (P ⊗ₘ η) ∧
      (∫ p, nsq (p.1.2 - p.2) ∂(P ⊗ₘ η)) ≤
        2 * (klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel m v)).toReal := by
  let e := relayGaussianStandardize hm hv
  let P := (ρ ⊗ₘ κ).map e
  let Q := ρ ⊗ₘ gaussianProbeKernel m v
  let ψ := Prod.snd ∘ e
  let κ' := (Kernel.id ×ₖ κ).map ψ
  let γ := Kernel.const F (gam n 1)
  have hψ : Measurable ψ := measurable_snd.comp e.measurable
  haveI : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ hψ
  haveI : IsMarkovKernel (gaussianProbeKernel m v) := gaussianProbeKernel_isMarkov hm hv
  have hP : P = ρ ⊗ₘ κ' := relayGaussianStandardize_compProd ρ κ hm hv
  have hQ : Q.map e = ρ.prod (gam n 1) := relayGaussianStandardize_reference ρ hm hv
  have hKL : klDiv P (ρ.prod (gam n 1)) = klDiv (ρ ⊗ₘ κ) Q := by
    rw [← hQ]
    refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
    have h := klDiv_map_le P (Q.map e) e.symm.measurable
    change klDiv (((ρ ⊗ₘ κ).map e).map e.symm) ((Q.map e).map e.symm) ≤ _ at h
    rw [Measure.map_map e.symm.measurable e.measurable, Measure.map_map e.symm.measurable e.measurable,
      show e.symm ∘ e = id from e.symm_comp_self, Measure.map_id, Measure.map_id] at h
    exact h
  have hAc' (f : F) : κ' f ≪ γ f := by
    have hMap (τ : Kernel F (V n)) [IsMarkovKernel τ] :
        ((Kernel.id ×ₖ τ).map ψ) f = (τ f).map (fun z => ψ (f, z)) := by
      rw [Kernel.map_apply _ hψ, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
        Measure.map_map hψ measurable_prodMk_left]
      rfl
    have hReference : (gaussianProbeKernel m v f).map (fun z => ψ (f, z)) = γ f := by
      have hF : Measurable (fun z : V n => m f + Real.sqrt v • z) :=
        measurable_const.add ((measurable_const (a := Real.sqrt v)).smul measurable_id)
      have hψf : Measurable (fun z : V n => ψ (f, z)) := hψ.comp measurable_prodMk_left
      rw [gaussianProbeKernel_map_gam hm hv, Measure.map_map hψf hF]
      have hInv : (fun z => ψ (f, z)) ∘ (fun z => m f + Real.sqrt v • z) = id := by
        funext z
        exact congrArg Prod.snd (e.apply_symm_apply (f, z))
      rw [hInv, Measure.map_id, Kernel.const_apply]
    rw [hMap, ← hReference]
    exact (hAc f).map (hψ.comp measurable_prodMk_left)
  have hDensity : κ' = γ.withDensity (κ'.rnDeriv γ) :=
    Kernel.ext fun f => (Kernel.withDensity_rnDeriv_eq (hAc' f)).symm
  have hAvg : (∫⁻ f, klDiv (κ' f) (gam n 1) ∂ρ) = klDiv (ρ ⊗ₘ κ) Q := by
    rw [← hKL, hP, ← Measure.compProd_const]
    exact (klDiv_compProd_eq_lintegral_of_density ρ κ' γ (d := κ'.rnDeriv γ)
      (κ'.measurable_rnDeriv γ) hDensity).symm
  have hFin' : (∫⁻ f, klDiv (κ' f) (gam n 1) ∂ρ) ≠ ⊤ := by rwa [hAvg]
  obtain ⟨η, hη, hGaussian, hInt, hCost⟩ :=
    conditionalGaussianT2_integrated_cost hCT ρ κ' hFin'
  letI := hη
  let cost (p : (F × V n) × V n) := nsq (p.1.2 - p.2)
  have hSame : P ⊗ₘ η = (ρ ⊗ₘ κ') ⊗ₘ η := congrArg (fun R => R ⊗ₘ η) hP
  have hGaussian' : ((P ⊗ₘ η).map (fun p => (p.1.1, p.2))) = ρ.prod (gam n 1) :=
    hSame.symm ▸ relayProbeInnovation_draw_oldHistory_law ρ κ' η hGaussian
  have iNew : Integrable cost (P ⊗ₘ η) := hSame.symm ▸ hInt
  have hCost' : (∫ p, cost p ∂(P ⊗ₘ η)) ≤ 2 * (klDiv (ρ ⊗ₘ κ) Q).toReal := by
    rw [hSame]
    exact hAvg ▸ hCost
  exact ⟨η, hη, hGaussian', iNew, hCost'⟩

/-- The conditional transport can be sampled on an extension of the original
space. It preserves the full original law and couples the original synthetic
output to an exact Gaussian output with a fresh standard noise. -/
theorem relayEmulated_extend_transport {Ω : Type*} {F : Type}
    [MeasurableSpace Ω] [MeasurableSpace F] {n : ℕ}
    (hCT : ConditionalGaussianT2) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → F} (hX : Measurable X) {B : Ω → V n} (hB : Measurable B)
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hJoint : μ.map (fun z => (X z, B z)) = (μ.map X) ⊗ₘ κ)
    (hAc : ∀ f, κ f ≪ gaussianProbeKernel m v f)
    (hFin : klDiv ((μ.map X) ⊗ₘ κ) ((μ.map X) ⊗ₘ gaussianProbeKernel m v) ≠ ⊤) :
    ∃ (η : Kernel Ω (V n)) (_ : IsMarkovKernel η),
      let P := μ ⊗ₘ η
      let Bstar (p : Ω × V n) := m (X p.1) + Real.sqrt v • p.2
      P.map Prod.fst = μ ∧
      P.map (fun p => (X p.1, p.2)) = (μ.map X).prod (gam n 1) ∧
      Integrable (fun p => nsq (B p.1 - Bstar p)) P ∧
      (∫ p, nsq (B p.1 - Bstar p) ∂P) ≤
        2 * v * (klDiv ((μ.map X) ⊗ₘ κ) ((μ.map X) ⊗ₘ gaussianProbeKernel m v)).toReal := by
  let ρ := μ.map X
  let e := relayGaussianStandardize hm hv
  let W (z : Ω) := (X z, B z)
  let T := e ∘ W
  have hW : Measurable W := hX.prodMk hB
  have hT : Measurable T := e.measurable.comp hW
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hTlaw : μ.map T = (ρ ⊗ₘ κ).map e := by
    change μ.map (e ∘ W) = _
    rw [← Measure.map_map e.measurable hW, hJoint]
  obtain ⟨η, hη, hGaussian, hInt, hCost⟩ :=
    relayEmulated_standardized_transport hCT ρ κ hm hv hAc hFin
  letI := hη
  let K := η.comap T hT
  let P := μ ⊗ₘ K
  let Bstar (p : Ω × V n) := m (X p.1) + Real.sqrt v • p.2
  let ψ := Prod.map T (id : V n → V n)
  let Q := (ρ ⊗ₘ κ).map e ⊗ₘ η
  let L (p : (F × V n) × V n) := nsq (p.1.2 - p.2)
  have hψ : Measurable ψ := (hT.comp measurable_fst).prodMk measurable_snd
  have hMap : P.map ψ = Q := by
    change (μ ⊗ₘ η.comap T hT).map (Prod.map T id) = _
    rw [map_state_compProd_comap μ η hT, hTlaw]
  have hL : Measurable L :=
    measurable_nsq.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hScale (p : Ω × V n) : B p.1 - Bstar p = Real.sqrt v • ((ψ p).1.2 - (ψ p).2) := by
    have hs : (Real.sqrt v) ≠ 0 := (Real.sqrt_pos.2 hv).ne'
    change B p.1 - (m (X p.1) + Real.sqrt v • p.2) =
      Real.sqrt v • ((Real.sqrt v)⁻¹ • (B p.1 - m (X p.1)) - p.2)
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hs, one_smul, sub_add_eq_sub_sub]
  have hSq (p : Ω × V n) : nsq (B p.1 - Bstar p) = v * L (ψ p) := by
    rw [hScale, nsq_smul, Real.sq_sqrt hv.le] <;> rfl
  have hInt' : Integrable (fun p => L (ψ p)) P :=
    (integrable_map_measure hL.aestronglyMeasurable hψ.aemeasurable).1 (hMap.symm ▸ hInt)
  refine ⟨K, inferInstance, Measure.fst_compProd _ _, ?_, ?_, ?_⟩
  · let O (p : (F × V n) × V n) := (p.1.1, p.2)
    have hO : Measurable O := (measurable_fst.comp measurable_fst).prodMk measurable_snd
    change P.map (O ∘ ψ) = _
    rw [← Measure.map_map hO hψ, hMap]
    exact hGaussian
  · exact (hInt'.const_mul v).congr (ae_of_all _ fun p => (hSq p).symm)
  · change (∫ p, nsq (B p.1 - Bstar p) ∂P) ≤ _
    simp_rw [hSq]
    have hValue : (∫ p, L (ψ p) ∂P) = ∫ p, L p ∂Q := by
      rw [← integral_map hψ.aemeasurable hL.aestronglyMeasurable, hMap]
    rw [integral_const_mul, hValue]
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hCost hv.le

set_option maxHeartbeats 550000 in
/-- Finite joint divergence suffices for the original-space conditional
transport. Replace the physical disintegration by the reference only on its
exceptional null set. -/
theorem relayEmulated_extend_transport_of_finite {Ω : Type*} {F : Type}
    [MeasurableSpace Ω] [MeasurableSpace F] {n : ℕ}
    (hCT : ConditionalGaussianT2) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → F} (hX : Measurable X) {B : Ω → V n} (hB : Measurable B)
    (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {m : F → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hJoint : μ.map (fun z => (X z, B z)) = (μ.map X) ⊗ₘ κ)
    (hFin : klDiv ((μ.map X) ⊗ₘ κ) ((μ.map X) ⊗ₘ gaussianProbeKernel m v) ≠ ⊤) :
    ∃ (η : Kernel Ω (V n)) (_ : IsMarkovKernel η),
      let P := μ ⊗ₘ η
      let Bstar (p : Ω × V n) := m (X p.1) + Real.sqrt v • p.2
      P.map Prod.fst = μ ∧
      P.map (fun p => (X p.1, p.2)) = (μ.map X).prod (gam n 1) ∧
      Integrable (fun p => nsq (B p.1 - Bstar p)) P ∧
      (∫ p, nsq (B p.1 - Bstar p) ∂P) ≤
        2 * v * (klDiv ((μ.map X) ⊗ₘ κ) ((μ.map X) ⊗ₘ gaussianProbeKernel m v)).toReal := by
  classical
  let ρ := μ.map X
  let γ := gaussianProbeKernel m v
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  haveI : IsMarkovKernel γ := gaussianProbeKernel_isMarkov hm hv
  let A := {f | κ f ≪ γ f}
  have hA : MeasurableSet A := Kernel.measurableSet_absolutelyContinuous κ γ
  let κ' := Kernel.piecewise hA κ γ
  haveI : IsMarkovKernel κ' := inferInstanceAs (IsMarkovKernel (Kernel.piecewise hA κ γ))
  have hAc : (ρ ⊗ₘ κ) ≪ (ρ ⊗ₘ γ) := (klDiv_ne_top_iff.mp hFin).1
  have hEq : κ' =ᵐ[ρ] κ := by
    filter_upwards [hAc.kernel_of_compProd] with f hf
    change Kernel.piecewise hA κ γ f = κ f
    rw [Kernel.piecewise_apply]
    exact if_pos hf
  have hAc' (f : F) : κ' f ≪ γ f := by
    change Kernel.piecewise hA κ γ f ≪ γ f
    rw [Kernel.piecewise_apply]
    split_ifs with hf
    · exact hf
    · rfl
  have hSame : ρ ⊗ₘ κ' = ρ ⊗ₘ κ := Measure.compProd_congr hEq
  have hJoint' : μ.map (fun z => (X z, B z)) = ρ ⊗ₘ κ' := hJoint.trans hSame.symm
  have hFin' : klDiv (ρ ⊗ₘ κ') (ρ ⊗ₘ γ) ≠ ⊤ := by rwa [hSame]
  obtain ⟨η, hη, hProj, hFresh, hInt, hCost⟩ :=
    relayEmulated_extend_transport hCT μ hX hB κ' hm hv hJoint' hAc' hFin'
  change (∫ p, nsq (B p.1 - (m (X p.1) + Real.sqrt v • p.2)) ∂(μ ⊗ₘ η)) ≤
    2 * v * (klDiv (ρ ⊗ₘ κ') (ρ ⊗ₘ γ)).toReal at hCost
  rw [hSame] at hCost
  exact ⟨η, hη, hProj, hFresh, hInt, hCost⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
