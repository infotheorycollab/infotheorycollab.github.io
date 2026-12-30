import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedActualLaw
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedError
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticTower

/-! The emulation KL components are the actual synthetic marginal and posterior costs. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

set_option maxHeartbeats 550000 in
/-- On the actual synthetic experiment, both KL components are finite and their
normalized sum is the posterior divergence of the original scalar probe. -/
theorem relayEmulated_physical_kl_split [NeZero M] [NeZero K] (hn : 0 < n)
    (S t : ℝ) {w : ℝ} (hw : 0 < w) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := Fin M × V n × V n
    let F := (Set.range c.x × Fin K) × V n
    let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
    let ρ := (priorLaw n π).map ξ
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let m (f : F) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    let X (f : F) := f.1.1.val
    let θ (f : F) := m f - (v * Real.sqrt S) • X f
    let b₁ (f : F) := m f + (w * Real.sqrt S) • X f
    let z₁ (p : F × V n) := (v / q) • p.2 + (w / q) • θ p.1
    let P := (relaySyntheticLaw n π).map (fun p => ((ξ p.1, c.relaySyntheticB S w p), c.Z S p.1))
    let D₁ := klDiv P.fst (ρ ⊗ₘ gaussianProbeKernel b₁ q)
    let D₂ := klDiv P (P.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))
    0 < v ∧ Measurable m ∧ P.fst.fst = ρ ∧ D₁ ≠ ⊤ ∧ D₂ ≠ ⊤ ∧
      D₁.toReal / (n : ℝ) + D₂.toReal / (n : ℝ) =
        c.compressed.relayProbeKappa S t (π.map c.compressedLabel) := by
  let Ω := Fin M × V n × V n
  let F := (Set.range c.x × Fin K) × V n
  let μ := priorLaw n π
  let ξ (p : Ω) : F := (c.actualCodewordState S p, c.relayProbe S t p)
  let ρ := μ.map ξ
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let m (f : F) := WithLp.ofLp
    (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  let X (f : F) := f.1.1.val
  let θ (f : F) := m f - (v * Real.sqrt S) • X f
  let b₀ (p : F × V n) := p.2 + (w * Real.sqrt S) • X p.1
  let b₁ (f : F) := m f + (w * Real.sqrt S) • X f
  let z₁ (p : F × V n) := (v / q) • p.2 + (w / q) • θ p.1
  let ξB (p : Ω × V n) := (ξ p.1, c.relaySyntheticB S w p)
  let all (p : Ω × V n) := (ξB p, c.Z S p.1)
  let P := (relaySyntheticLaw n π).map all
  let P₀ := ρ ⊗ₘ κ
  let γ := gaussianProbeKernel b₀ w
  let D₁ := klDiv P.fst (ρ ⊗ₘ gaussianProbeKernel b₁ q)
  let D₂ := klDiv P (P.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))
  have hX : Measurable X := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable (c.Z S) := c.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ).add (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := (c.measurable_actualCodewordState S).prodMk hA
  have hB : Measurable (c.relaySyntheticB S w) := c.measurable_relaySyntheticB S w
  have hξB : Measurable ξB := (hξ.comp measurable_fst).prodMk hB
  have hall : Measurable all := hξB.prodMk (hZ.comp measurable_fst)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P₀ := inferInstanceAs (IsProbabilityMeasure (ρ ⊗ₘ κ))
  obtain ⟨hv, hm, hFin, hK⟩ := c.relayEmulated_actual_referenceKL hn S t π
  let T (p : (F × V n) × V n) := ((p.1.1, p.2), p.1.2)
  let U (p : Ω × V n) := ((ξ p.1, c.Z S p.1), c.relaySyntheticB S w p)
  have hT : Measurable T := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
    (measurable_snd.comp measurable_fst)
  have hU : Measurable U := ((hξ.comp measurable_fst).prodMk (hZ.comp measurable_fst)).prodMk hB
  have hP : P = (P₀ ⊗ₘ γ).map T := by
    change (relaySyntheticLaw n π).map (T ∘ U) = _
    rw [← Measure.map_map hT hU, c.relayEmulated_actual_jointLaw S t hw π]
  have hρ : P.fst.fst = ρ := by
    change ((P.map Prod.fst).map Prod.fst) = _
    rw [Measure.map_map measurable_fst measurable_fst]
    change ((relaySyntheticLaw n π).map all).map (Prod.fst ∘ Prod.fst) = _
    rw [Measure.map_map (measurable_fst.comp measurable_fst) hall]
    change (relaySyntheticLaw n π).map (ξ ∘ Prod.fst) = μ.map ξ
    rw [← Measure.map_map hξ measurable_fst, (relaySyntheticLaw_extension π).1]
  obtain ⟨hD₁, hD₂, hSum⟩ := relayEmulated_finite_kl_split P₀ ρ hX hm S hv hw hFin
  change klDiv ((P₀ ⊗ₘ γ).map T).fst (ρ ⊗ₘ gaussianProbeKernel b₁ q) ≠ ⊤ at hD₁
  change klDiv ((P₀ ⊗ₘ γ).map T)
    (((P₀ ⊗ₘ γ).map T).fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q)) ≠ ⊤ at hD₂
  change (klDiv P₀ (ρ ⊗ₘ gaussianProbeKernel m v)).toReal / (n : ℝ) =
    (klDiv ((P₀ ⊗ₘ γ).map T).fst (ρ ⊗ₘ gaussianProbeKernel b₁ q)).toReal / (n : ℝ) +
    (klDiv ((P₀ ⊗ₘ γ).map T)
      (((P₀ ⊗ₘ γ).map T).fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))).toReal / (n : ℝ) at hSum
  rw [← hP] at hD₁ hD₂ hSum
  change (klDiv P₀ (ρ ⊗ₘ gaussianProbeKernel m v)).toReal / (n : ℝ) = _ + _ at hSum
  refine ⟨hv, hm, hρ, hD₁, hD₂, hSum.symm.trans ?_⟩
  change (1 / (n : ℝ)) * (klDiv P₀ (ρ ⊗ₘ gaussianProbeKernel m v)).toReal = _ at hK
  rwa [div_eq_mul_inv, mul_comm, ← one_div]

set_option maxHeartbeats 550000 in
/-- The physical posterior after the synthetic observation has the same mean
as the receiver's posterior without the transmitted codeword, by Lemma 6(i). -/
theorem relayEmulated_physical_conditionalPosterior [NeZero M] [NeZero K]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := relaySyntheticLaw n π
    let Z (p : Ω) := c.Z S p.1
    let ξB (p : Ω) : F × V n :=
      ((c.actualCodewordState S p.1, c.relayProbe S t p.1), c.relaySyntheticB S w p)
    let P := μ.map (fun p => (ξB p, Z p))
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let σ := MeasurableSpace.comap (c.relaySyntheticObserved S t w) inferInstance
    μ[enc ∘ Z | σ] =ᵐ[μ] fun p => ∫ z, enc z ∂(P.condKernel (ξB p)) := by
  let Ω := (Fin M × V n × V n) × V n
  let F := (Set.range c.x × Fin K) × V n
  let O := Fin K × V n × V n
  let μ := relaySyntheticLaw n π
  let Z (p : Ω) := c.Z S p.1
  let X (p : Ω) := c.x p.1.1
  let B := c.relaySyntheticB S w
  let ξB (p : Ω) : F × V n := ((c.actualCodewordState S p.1, c.relayProbe S t p.1), B p)
  let obs := c.relaySyntheticObserved S t w
  let obsX (p : Ω) := (obs p, X p)
  let P := μ.map (fun p => (ξB p, Z p))
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hX : Measurable X := (measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξB := (((c.measurable_actualCodewordState S).prodMk hA).comp measurable_fst).prodMk hB
  have hObs : Measurable obs := c.measurable_relaySyntheticObserved S t w
  let emb : MeasurableEmbedding (Subtype.val : Set.range c.x → V n) :=
    MeasurableEmbedding.subtype_coe (Set.finite_range c.x).measurableSet
  let erase (p : F × V n) : O × V n := ((p.1.1.2, p.1.2, p.2), p.1.1.1.val)
  let recover (p : O × V n) : F × V n := (((emb.invFun p.2, p.1.1), p.1.2.1), p.1.2.2)
  have hErase : Measurable erase :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_subtype_coe.comp (measurable_fst.comp (measurable_fst.comp measurable_fst)))
  have hRecover : Measurable recover :=
    (((emb.measurable_invFun.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hEraseEq : erase ∘ ξB = obsX := rfl
  have hRecoverEq : recover ∘ obsX = ξB := by
    funext p
    change (((emb.invFun (c.x p.1.1), c.J S p.1), c.relayProbe S t p.1), B p) = _
    exact congrArg (fun x => (((x, c.J S p.1), c.relayProbe S t p.1), B p))
      (emb.leftInverse_invFun (c.codewordLabel p.1.1))
  have hSig : MeasurableSpace.comap obsX inferInstance = MeasurableSpace.comap ξB inferInstance := by
    apply le_antisymm
    · rw [← hEraseEq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hErase.comap_le
    · rw [← hRecoverEq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hRecover.comap_le
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (hξ.prodMk hZ).aemeasurable).2 inferInstance
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hLp : MemLp (enc ∘ Z) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (Z p)‖ ^ 2) μ
    simp_rw [hNorm]
    exact (c.relay_output_sq_integrable_prior S π).comp_fst (gam n 1)
  have iZ := hLp.integrable (by norm_num)
  have hPfst : P.fst = μ.map ξB := by
    change (μ.map (fun p => (ξB p, Z p))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hξ.prodMk hZ)] <;> rfl
  have hDis : μ.map (fun p => (ξB p, Z p)) = (μ.map ξB) ⊗ₘ P.condKernel := by
    rw [← hPfst]
    exact (P.disintegrate P.condKernel).symm
  have hCond := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := μ) hξ hZ hDis
  have hMean := condExp_ae_eq_integral_condDistrib hξ hZ.aemeasurable hEnc iZ
  have hPost : μ[enc ∘ Z | MeasurableSpace.comap ξB inferInstance] =ᵐ[μ]
      fun p => ∫ z, enc z ∂P.condKernel (ξB p) := by
    filter_upwards [hMean, ae_of_ae_map hξ.aemeasurable hCond] with p hp hk
    exact hp.trans (congrArg (fun ν : Measure (V n) => ∫ z, enc z ∂ν) hk)
  have hIndependent := (c.relaySynthetic_condIndep_codeword hS t hw π).symm
  have hWithout := condExp_eq_of_condIndepFun μ hObs hX hZ hEnc iZ hIndependent
  change μ[enc ∘ Z | MeasurableSpace.comap obsX inferInstance] =ᵐ[μ]
    μ[enc ∘ Z | MeasurableSpace.comap obs inferInstance] at hWithout
  rw [hSig] at hWithout
  exact hWithout.symm.trans hPost

set_option maxHeartbeats 550000 in
/-- The conditional transport for the actual synthetic observation preserves
its full probability space. The appended standard Gaussian is fresh given the
actual codeword, relay index, and probe. -/
theorem relayEmulated_physical_transport [NeZero M] [NeZero K]
    (hCT : ConditionalGaussianT2) (hn : 0 < n) (S t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := relaySyntheticLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
    let Z (p : Ω) := c.Z S p.1
    let B := c.relaySyntheticB S w
    let P := μ.map (fun p => ((ξ p, B p), Z p))
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let m (f : F) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    let b₁ (f : F) := m f + (w * Real.sqrt S) • f.1.1.val
    let D₁ := klDiv P.fst ((μ.map ξ) ⊗ₘ gaussianProbeKernel b₁ q)
    ∃ (η : Kernel Ω (V n)) (_ : IsMarkovKernel η),
      let Q := μ ⊗ₘ η
      let Bstar (p : Ω × V n) := b₁ (ξ p.1) + Real.sqrt q • p.2
      Q.map Prod.fst = μ ∧
      Q.map (fun p => (ξ p.1, p.2)) = (μ.map ξ).prod (gam n 1) ∧
      Integrable (fun p => nsq (B p.1 - Bstar p)) Q ∧
      (∫ p, nsq (B p.1 - Bstar p) ∂Q) ≤ 2 * q * D₁.toReal := by
  let Ω := (Fin M × V n × V n) × V n
  let F := (Set.range c.x × Fin K) × V n
  let μ := relaySyntheticLaw n π
  let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
  let Z (p : Ω) := c.Z S p.1
  let B := c.relaySyntheticB S w
  let P := μ.map (fun p => ((ξ p, B p), Z p))
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let κB := condDistrib B ξ μ
  let m (f : F) := WithLp.ofLp
    (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  let X (f : F) := f.1.1.val
  let b₁ (f : F) := m f + (w * Real.sqrt S) • X f
  let ν := gaussianProbeKernel b₁ q
  have hX : Measurable X := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := ((c.measurable_actualCodewordState S).prodMk hA).comp measurable_fst
  obtain ⟨hv, hm, hρ, hD₁, _, _⟩ := c.relayEmulated_physical_kl_split hn S t hw π
  have hq : 0 < q := add_pos hv hw
  have hb₁ : Measurable b₁ := hm.add ((measurable_const (a := w * Real.sqrt S)).smul hX)
  have hFst : P.fst = μ.map (fun p => (ξ p, B p)) := by
    change (μ.map (fun p => ((ξ p, B p), Z p))).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((hξ.prodMk hB).prodMk hZ)] <;> rfl
  have hState : P.fst.fst = μ.map ξ := by
    change P.fst.map Prod.fst = _
    rw [hFst, Measure.map_map measurable_fst (hξ.prodMk hB)] <;> rfl
  have hJoint : μ.map (fun p => (ξ p, B p)) = (μ.map ξ) ⊗ₘ κB :=
    (compProd_map_condDistrib hξ.aemeasurable hB.aemeasurable).symm
  have hD₁' : klDiv P.fst (P.fst.fst ⊗ₘ ν) ≠ ⊤ := by
    change P.fst.fst = _ at hρ
    rw [hρ]
    exact hD₁
  have hFin : klDiv ((μ.map ξ) ⊗ₘ κB) ((μ.map ξ) ⊗ₘ ν) ≠ ⊤ := by
    rwa [← hJoint, ← hFst, ← hState]
  obtain ⟨η, hη, hProj, hFresh, hInt, hCost⟩ :=
    relayEmulated_extend_transport_of_finite hCT μ hξ hB κB hb₁ hq hJoint hFin
  refine ⟨η, hη, hProj, hFresh, hInt, ?_⟩
  rw [← hJoint, ← hFst] at hCost
  exact hCost

set_option maxHeartbeats 650000 in
/-- The physical shift correction is square-integrable and its cost is
controlled by the second KL component on the actual relay experiment. -/
theorem relayEmulated_physical_shift_error [NeZero M] [NeZero K]
    (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := relaySyntheticLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
    let Z (p : Ω) := c.Z S p.1
    let B := c.relaySyntheticB S w
    let P := μ.map (fun p => ((ξ p, B p), Z p))
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let m (f : F) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    let θ (f : F) := m f - (v * Real.sqrt S) • f.1.1.val
    let z₁ (p : F × V n) := (v / q) • p.2 + (w / q) • θ p.1
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let σ := MeasurableSpace.comap (c.relaySyntheticObserved S t w) inferInstance
    let θhat (p : Ω) := (q / w) • (WithLp.ofLp (μ[enc ∘ Z | σ] p) - (v / q) • B p)
    let D₂ := klDiv P (P.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))
    Integrable (fun p => nsq (θhat p - θ (ξ p))) μ ∧
      (∫ p, nsq (θhat p - θ (ξ p)) ∂μ) ≤ 2 * v * q / w * D₂.toReal := by
  let Ω := (Fin M × V n × V n) × V n
  let ambient : MeasurableSpace Ω := Prod.instMeasurableSpace
  let F := (Set.range c.x × Fin K) × V n
  let μ := relaySyntheticLaw n π
  let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
  let Z (p : Ω) := c.Z S p.1
  let B := c.relaySyntheticB S w
  let H (p : Ω) := (ξ p, B p)
  let P := μ.map (fun p => (H p, Z p))
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let m (f : F) := WithLp.ofLp
    (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  let X (f : F) := f.1.1.val
  let θ (f : F) := m f - (v * Real.sqrt S) • X f
  let z₁ (p : F × V n) := (v / q) • p.2 + (w / q) • θ p.1
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let σ := MeasurableSpace.comap (c.relaySyntheticObserved S t w) inferInstance
  letI : MeasurableSpace Ω := ambient
  let θhat (p : Ω) := (q / w) • (dec (μ[enc ∘ Z | σ] p) - (v / q) • B p)
  let M (p : F × V n) := dec (∫ z, enc z ∂P.condKernel p)
  let Δ (p : F × V n) := (q / w) • (M p - (v / q) • p.2) - θ p.1
  have hX : Measurable X := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := ((c.measurable_actualCodewordState S).prodMk hA).comp measurable_fst
  have hH : Measurable H := hξ.prodMk hB
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  haveI : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff
    (hH.prodMk hZ).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure P.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hFst : P.fst = μ.map H := by
    change (μ.map (fun p => (H p, Z p))).map Prod.fst = _
    rw [Measure.map_map measurable_fst (hH.prodMk hZ)] <;> rfl
  obtain ⟨hv, hm, _, _, hD₂, _⟩ := c.relayEmulated_physical_kl_split hn S t hw π
  have hθ : Measurable θ := hm.sub ((measurable_const (a := v * Real.sqrt S)).smul hX)
  have hDis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  have hFin : klDiv (P.fst ⊗ₘ P.condKernel)
      (P.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q)) ≠ ⊤ := by
    rw [hDis]
    exact hD₂
  have iZ : Integrable (fun p => nsq (Z p)) μ :=
    (c.relay_output_sq_integrable_prior S π).comp_fst (gam n 1)
  have hSq : Measurable (fun p : (F × V n) × V n => nsq p.2) := measurable_nsq.comp measurable_snd
  have iZP : Integrable (fun p : (F × V n) × V n => nsq p.2) P :=
    (integrable_map_measure hSq.aestronglyMeasurable (hH.prodMk hZ).aemeasurable).2 iZ
  have iPosterior : ∀ᵐ f ∂P.fst, Integrable (nsq : V n → ℝ) (P.condKernel f) :=
    ((Measure.integrable_compProd_iff hSq.aestronglyMeasurable).1 (hDis.symm ▸ iZP)).1
  obtain ⟨iΔ, hCost⟩ := relayEmulated_shift_posterior_cost P.fst P.condKernel hθ hv hw iPosterior hFin
  change (∫ p, nsq (Δ p) ∂P.fst) ≤ 2 * v * q / w *
    (klDiv (P.fst ⊗ₘ P.condKernel) (P.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))).toReal at hCost
  rw [hDis] at hCost
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hM : Measurable M := hDec.comp (hEnc.integral_kernel (κ := P.condKernel)).measurable
  have hΔ : Measurable Δ := ((measurable_const (a := q / w)).smul
    (hM.sub ((measurable_const (a := v / q)).smul measurable_snd))).sub (hθ.comp measurable_fst)
  have hSqΔ : Measurable (fun p => nsq (Δ p)) := measurable_nsq.comp hΔ
  have hErr : (fun p => nsq (θhat p - θ (ξ p))) =ᵐ[μ] fun p => nsq (Δ (H p)) := by
    filter_upwards [c.relayEmulated_physical_conditionalPosterior hS t hw π] with p hp
    change μ[enc ∘ Z | σ] p = ∫ z, enc z ∂P.condKernel (H p) at hp
    change nsq ((q / w) • (dec (μ[enc ∘ Z | σ] p) - (v / q) • B p) - θ (ξ p)) = _
    rw [hp] <;> rfl
  have iΔ' : Integrable (fun p => nsq (Δ (H p))) μ :=
    (integrable_map_measure hSqΔ.aestronglyMeasurable hH.aemeasurable).1 (hFst ▸ iΔ)
  refine ⟨iΔ'.congr hErr.symm, ?_⟩
  rw [integral_congr_ae hErr, ← integral_map hH.aemeasurable hSqΔ.aestronglyMeasurable, ← hFst]
  exact hCost

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
