import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedPhysicalSplit
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticUnbiased

/-! The original and emulated Gaussian outputs share the conditional center. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- A true codeword recorded in its finite support generates the same
conditioning space as its value in the ambient Euclidean block. -/
theorem relayCodewordProbe_comap [NeZero M] {Ω : Type*}
    (F : Ω → (Set.range c.x × Fin K) × V n) :
    MeasurableSpace.comap (fun p => (((F p).1.1.val, (F p).1.2), (F p).2)) inferInstance =
      MeasurableSpace.comap F inferInstance := by
  let coe : (Set.range c.x × Fin K) × V n → (V n × Fin K) × V n :=
    fun f => ((f.1.1.val, f.1.2), f.2)
  let e : MeasurableEmbedding (Subtype.val : Set.range c.x → V n) :=
    MeasurableEmbedding.subtype_coe (Set.finite_range c.x).measurableSet
  let sub : (V n × Fin K) × V n → (Set.range c.x × Fin K) × V n :=
    fun f => ((e.invFun f.1.1, f.1.2), f.2)
  have hcoe : Measurable coe := ((e.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hsub : Measurable sub := ((e.measurable_invFun.comp
    (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  have hi : sub ∘ (coe ∘ F) = F := by
    funext p
    exact congrArg (fun a => ((a, (F p).1.2), (F p).2)) (e.leftInverse_invFun (F p).1.1)
  change MeasurableSpace.comap (coe ∘ F) inferInstance = _
  apply le_antisymm
  · rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hcoe.comap_le
  · conv_lhs => rw [← hi, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hsub.comap_le

set_option maxHeartbeats 600000 in
/-- The two centers used for the physical synthetic output and the shift
estimate are expressed using the same original probe-posterior mean. -/
theorem relayEmulated_physical_centers [NeZero M] [NeZero K]
    {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let F := (Set.range c.x × Fin K) × V n
    let μ := relaySyntheticLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
    let Z (p : Ω) := c.Z S p.1
    let B := c.relaySyntheticB S w
    let O := c.relaySyntheticObserved S t w
    let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
    let m (f : F) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    let b₁ (f : F) := m f + (w * Real.sqrt S) • f.1.1.val
    let θ (f : F) := m f - (v * Real.sqrt S) • f.1.1.val
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let σ := MeasurableSpace.comap ξ inferInstance
    ∃ θhat : Fin K × V n × V n → V n, Measurable θhat ∧
      (∀ p, θhat (O p) = (q / w) •
        (WithLp.ofLp (μ[enc ∘ Z | MeasurableSpace.comap O inferInstance] p) - (v / q) • B p)) ∧
      Integrable (enc ∘ B) μ ∧ Integrable (enc ∘ θhat ∘ O) μ ∧
      μ[enc ∘ B | σ] =ᵐ[μ] enc ∘ b₁ ∘ ξ ∧
      μ[enc ∘ θhat ∘ O | σ] =ᵐ[μ] enc ∘ θ ∘ ξ := by
  let Ω₀ := Fin M × V n × V n
  let Ω := Ω₀ × V n
  let ambient : MeasurableSpace Ω := Prod.instMeasurableSpace
  let F := (Set.range c.x × Fin K) × V n
  let μ₀ := priorLaw n π
  let μ := relaySyntheticLaw n π
  let ξ₀ (p : Ω₀) : F := (c.actualCodewordState S p, c.relayProbe S t p)
  let ξ := ξ₀ ∘ (Prod.fst : Ω → Ω₀)
  let Z₀ := c.Z S
  let Z := Z₀ ∘ (Prod.fst : Ω → Ω₀)
  let B := c.relaySyntheticB S w
  let O := c.relaySyntheticObserved S t w
  let κ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let m (f : F) := dec (∫ z, enc z ∂(κ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  let b₁ (f : F) := m f + (w * Real.sqrt S) • f.1.1.val
  let θ (f : F) := m f - (v * Real.sqrt S) • f.1.1.val
  let σ := MeasurableSpace.comap ξ inferInstance
  let C (p : Ω) := ((c.x p.1.1, c.J S p.1), c.relayProbe S t p.1)
  letI : MeasurableSpace Ω := ambient
  have hSig : MeasurableSpace.comap C inferInstance = σ := c.relayCodewordProbe_comap ξ
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hZ₀ : Measurable Z₀ := c.measurable_Z S
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul hZ₀).add (measurable_snd.comp measurable_snd)
  have hξ₀ : Measurable ξ₀ := (c.measurable_actualCodewordState S).prodMk hA
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hLp : MemLp (enc ∘ Z₀) 2 μ₀ := by
    apply (memLp_two_iff_integrable_sq_norm (hEnc.comp_measurable hZ₀).aestronglyMeasurable).2
    change Integrable (fun p => ‖enc (Z₀ p)‖ ^ 2) μ₀
    simp_rw [hNorm]
    exact c.relay_output_sq_integrable_prior S π
  have iZ₀ := hLp.integrable (by norm_num)
  have hProjection : MeasurePreserving (Prod.fst : Ω → Ω₀) μ μ₀ :=
    ⟨measurable_fst, (relaySyntheticLaw_extension π).1⟩
  have hMeanLift := relayConditionalMean_pullback μ μ₀ hProjection hξ₀ hZ₀ iZ₀
  have hMeanOriginal := c.relayEmulated_actual_posteriorMean S t π
  have hMean : μ[enc ∘ Z | σ] =ᵐ[μ] enc ∘ m ∘ ξ := hMeanLift.trans
    (hProjection.quasiMeasurePreserving.ae hMeanOriginal)
  obtain ⟨θhat, hθhat, hθhatEq, hUnbiased⟩ := c.relaySynthetic_shift_unbiased hS t hw π
  obtain ⟨iB, hB⟩ := c.relaySynthetic_observation_condMean S t w π
  change μ[enc ∘ θhat ∘ O | MeasurableSpace.comap C inferInstance] =ᵐ[μ] _ at hUnbiased
  change μ[enc ∘ B | MeasurableSpace.comap C inferInstance] =ᵐ[μ] _ at hB
  rw [hSig] at hUnbiased hB
  have iTheta : Integrable (enc ∘ θhat ∘ O) μ := by
    let U := μ[enc ∘ Z | MeasurableSpace.comap O inferInstance]
    have iU : Integrable U μ := integrable_condExp
    have hEq : enc ∘ θhat ∘ O = (q / w) • (U - (v / q) • (enc ∘ B)) := by
      funext p
      change enc (θhat (O p)) = _
      rw [hθhatEq p] <;> rfl
    rw [hEq]
    exact (iU.sub (iB.smul (v / q))).smul (q / w)
  refine ⟨θhat, hθhat, hθhatEq, iB, iTheta, ?_, ?_⟩
  · refine hB.trans ?_
    filter_upwards [hMean] with z hz
    change μ[enc ∘ Z | σ] z + (w * Real.sqrt S) • enc (c.x z.1.1) = enc (b₁ (ξ z))
    rw [hz] <;> rfl
  · refine hUnbiased.trans ?_
    filter_upwards [hMean] with z hz
    change μ[enc ∘ Z | σ] z - (v * Real.sqrt S) • enc (c.x z.1.1) = enc (θ (ξ z))
    rw [hz] <;> rfl

set_option maxHeartbeats 850000 in
/-- Lemma 7 on the physical relay experiment. The extension preserves the full
original law, supplies a standard Gaussian independent of the actual relay
state and probe, and gives the stated centered emulation error. -/
theorem relayEmulated_channel [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hn : 0 < n) {S : ℝ} (hS : 0 ≤ S) (t : ℝ) {w : ℝ} (hw : 0 < w)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let Ω := (Fin M × V n × V n) × V n
    let F := (Set.range c.x × Fin K) × V n
    let O := Fin K × V n × V n
    let μ := relaySyntheticLaw n π
    let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
    let Z (p : Ω) := c.Z S p.1
    let B := c.relaySyntheticB S w
    let obs := c.relaySyntheticObserved S t w
    let v := c.relayProbeMeanRisk_prior S t π
    let q := v + w
    let κ := c.compressed.relayProbeKappa S t (π.map c.compressedLabel)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    ∃ (η : Kernel Ω (V n)) (_ : IsMarkovKernel η) (θhat : O → V n), Measurable θhat ∧
      (∀ p, θhat (obs p) = (q / w) •
        (WithLp.ofLp (μ[enc ∘ Z | MeasurableSpace.comap obs inferInstance] p) - (v / q) • B p)) ∧
      let P := μ ⊗ₘ η
      let U (p : Ω × V n) := Real.sqrt (q * S) • c.x p.1.1.1 + p.2
      let Uhat (p : Ω × V n) := (1 / Real.sqrt q) • (B p.1 - θhat (obs p.1))
      let E (p : Ω × V n) := Uhat p - U p
      P.map Prod.fst = μ ∧ P.map (fun p => (ξ p.1, p.2)) = (μ.map ξ).prod (gam n 1) ∧
      Integrable (fun p => nsq (E p)) P ∧
      P[enc ∘ E | MeasurableSpace.comap (ξ ∘ Prod.fst) inferInstance] =ᵐ[P] 0 ∧
      Real.sqrt ((1 / (n : ℝ)) * ∫ p, nsq (E p) ∂P) ≤ Real.sqrt (2 * (1 + v / w) * κ) := by
  let Ω := (Fin M × V n × V n) × V n
  let F := (Set.range c.x × Fin K) × V n
  let μ := relaySyntheticLaw n π
  let ξ (p : Ω) : F := (c.actualCodewordState S p.1, c.relayProbe S t p.1)
  let Z (p : Ω) := c.Z S p.1
  let B := c.relaySyntheticB S w
  let obs := c.relaySyntheticObserved S t w
  let Q := μ.map (fun p => ((ξ p, B p), Z p))
  let χ := relayProbeStatePosterior (c.actualCodewordSlice S) t
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let m (f : F) := WithLp.ofLp (∫ z, enc z ∂(χ f))
  let v := c.relayProbeMeanRisk_prior S t π
  let q := v + w
  let X (f : F) := f.1.1.val
  let b (f : F) := m f + (w * Real.sqrt S) • X f
  let θ (f : F) := m f - (v * Real.sqrt S) • X f
  let z₁ (p : F × V n) := (v / q) • p.2 + (w / q) • θ p.1
  let D₁ := InformationTheory.klDiv Q.fst (Q.fst.fst ⊗ₘ gaussianProbeKernel b q)
  let D₂ := InformationTheory.klDiv Q (Q.fst ⊗ₘ gaussianProbeKernel z₁ (v * w / q))
  let κ := c.compressed.relayProbeKappa S t (π.map c.compressedLabel)
  let κ₁ := D₁.toReal / (n : ℝ)
  let κ₂ := D₂.toReal / (n : ℝ)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hX : Measurable X := measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := (c.measurable_Z S).comp measurable_fst
  have hB : Measurable B := c.measurable_relaySyntheticB S w
  have hA : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hξ : Measurable ξ := ((c.measurable_actualCodewordState S).prodMk hA).comp measurable_fst
  have hObs : Measurable obs := c.measurable_relaySyntheticObserved S t w
  obtain ⟨hv, hm, hρ, _, _, hSum⟩ := c.relayEmulated_physical_kl_split hn S t hw π
  have hQfst : Q.fst = μ.map (fun p => (ξ p, B p)) := by
    change (μ.map (fun p => ((ξ p, B p), Z p))).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((hξ.prodMk hB).prodMk hZ)] <;> rfl
  have hState : Q.fst.fst = μ.map ξ := by
    change Q.fst.map Prod.fst = _
    rw [hQfst, Measure.map_map measurable_fst (hξ.prodMk hB)] <;> rfl
  have hκ : κ = κ₁ + κ₂ := by
    change Q.fst.fst = _ at hρ
    change _ / (n : ℝ) + _ / (n : ℝ) = κ at hSum
    simpa only [κ₁, κ₂, D₁, D₂, hρ] using hSum.symm
  have hκ₁ : 0 ≤ κ₁ := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hκ₂ : 0 ≤ κ₂ := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hb : Measurable b := hm.add ((measurable_const (a := w * Real.sqrt S)).smul hX)
  have hθ : Measurable θ := hm.sub ((measurable_const (a := v * Real.sqrt S)).smul hX)
  obtain ⟨η, hη, hProj, hFresh, iTransport, hTransport⟩ :=
    c.relayEmulated_physical_transport hCT hn S t hw π
  letI := hη
  let P := μ ⊗ₘ η
  obtain ⟨θhat, hHat, hHatEq, iB, iHat, hMeanB, hMeanHat⟩ :=
    c.relayEmulated_physical_centers hS t hw π
  let Θhat := θhat ∘ obs
  let T (p : Ω × V n) := b (ξ p.1) + Real.sqrt q • p.2
  let Δ (p : Ω) := Θhat p - θ (ξ p)
  have hProjection : MeasurePreserving (Prod.fst : Ω × V n → Ω) P μ := ⟨measurable_fst, hProj⟩
  obtain ⟨iShift, hShift⟩ := c.relayEmulated_physical_shift_error hn hS t hw π
  have hΔ : Measurable Δ := (hHat.comp hObs).sub (hθ.comp hξ)
  have hSqΔ : Measurable (fun p => nsq (Δ p)) := measurable_nsq.comp hΔ
  have hΔEq (p : Ω) : Δ p = (q / w) •
      (WithLp.ofLp (μ[enc ∘ Z | MeasurableSpace.comap obs inferInstance] p) - (v / q) • B p) - θ (ξ p) :=
    congrArg (fun a => a - θ (ξ p)) (hHatEq p)
  have iΔ : Integrable (fun p => nsq (Δ p)) μ := by
    simpa only [hΔEq] using iShift
  have hShiftCost : (∫ p, nsq (Δ p) ∂μ) ≤ 2 * v * q / w * D₂.toReal := by
    simpa only [hΔEq] using hShift
  have hCost₁ : (1 / (n : ℝ)) * (∫ p, nsq (B p.1 - T p) ∂P) ≤ 2 * q * κ₁ := by
    change (∫ p, nsq (B p.1 - T p) ∂P) ≤
      2 * q * (InformationTheory.klDiv Q.fst ((μ.map ξ) ⊗ₘ gaussianProbeKernel b q)).toReal at hTransport
    rw [← hState] at hTransport
    refine (mul_le_mul_of_nonneg_left hTransport (by positivity)).trans_eq ?_
    change (1 / (n : ℝ)) * (2 * q * D₁.toReal) = 2 * q * κ₁
    dsimp only [κ₁]
    ring
  have hCost₂ : (1 / (n : ℝ)) * (∫ p, nsq (Δ p.1) ∂P) ≤ 2 * v * q * κ₂ / w := by
    have hPull : (∫ p, nsq (Δ p.1) ∂P) = ∫ p, nsq (Δ p) ∂μ := by
      rw [← integral_map measurable_fst.aemeasurable hSqΔ.aestronglyMeasurable, hProj]
    rw [hPull]
    refine (mul_le_mul_of_nonneg_left hShiftCost (by positivity)).trans_eq ?_
    dsimp only [κ₂]
    ring
  have hErr := relayEmulated_centered_extension_error μ η hξ hB (hHat.comp hObs) hb hθ
    hv.le hw hκ₁ hκ₂ hκ integral_euclidean_gam_one hFresh iB iHat hMeanB hMeanHat iTransport
    (hProjection.integrable_comp_of_integrable iΔ) hCost₁ hCost₂
  let U (p : Ω × V n) := Real.sqrt (q * S) • c.x p.1.1.1 + p.2
  let Uhat (p : Ω × V n) := (1 / Real.sqrt q) • (B p.1 - Θhat p.1)
  have hq : 0 < q := add_pos hv hw
  have hU (p : Ω × V n) : (1 / Real.sqrt q) • (T p - θ (ξ p.1)) = U p := by
    have hScale : (1 / Real.sqrt q) * Real.sqrt q = 1 :=
      one_div_mul_cancel (Real.sqrt_pos.2 hq).ne'
    have hScaleX : (1 / Real.sqrt q) * (q * Real.sqrt S) = Real.sqrt (q * S) := by
      rw [Real.sqrt_mul hq.le]
      calc
        _ = ((1 / Real.sqrt q) * (Real.sqrt q) ^ 2) * Real.sqrt S := by
          rw [Real.sq_sqrt hq.le]
          ring
        _ = _ := by field_simp [(Real.sqrt_pos.2 hq).ne']
    have hShiftId : T p - θ (ξ p.1) = (q * Real.sqrt S) • X (ξ p.1) + Real.sqrt q • p.2 := by
      have hCoeff : w * Real.sqrt S + v * Real.sqrt S = q * Real.sqrt S := by dsimp [q]; ring
      dsimp only [T, b, θ]
      rw [← hCoeff, add_smul]
      abel
    rw [hShiftId, smul_add, smul_smul, smul_smul, hScale, one_smul, hScaleX] <;> rfl
  let raw (p : Ω × V n) := (1 / Real.sqrt q) • ((B p.1 - Θhat p.1) - (T p - θ (ξ p.1)))
  have hErrEq : raw = fun p => Uhat p - U p := by
    funext p
    change (1 / Real.sqrt q) • ((B p.1 - Θhat p.1) - (T p - θ (ξ p.1))) = _
    rw [smul_sub, hU] <;> rfl
  change Integrable (fun p => nsq (raw p)) P ∧
    P[enc ∘ raw | MeasurableSpace.comap (ξ ∘ Prod.fst) inferInstance] =ᵐ[P] 0 ∧
    Real.sqrt ((1 / (n : ℝ)) * ∫ p, nsq (raw p) ∂P) ≤ Real.sqrt (2 * (1 + v / w) * κ) at hErr
  rw [hErrEq] at hErr
  refine ⟨η, hη, θhat, hHat, hHatEq, hProj, hFresh, ?_⟩
  exact hErr

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
