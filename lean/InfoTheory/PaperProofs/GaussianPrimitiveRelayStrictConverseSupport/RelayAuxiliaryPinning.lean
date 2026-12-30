import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryMoments
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianInformation

/-! The operational auxiliary receiver bound for Gaussian relay pinning. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The conditional destination information on the Gaussian extension is bounded by the
ratio of a residual power bound and the variance of the fresh Gaussian noise. -/
theorem relayAuxiliaryConditionalInformation_le_of_stateLaw [NeZero M] (hn : 0 < n)
    (ρ : Measure (Fin M × Fin K)) [IsProbabilityMeasure ρ] (S12 S13 α a b : ℝ) (hb : 0 < b)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (u : ℝ) (hu : 0 < u)
    (hPower :
      let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
      let R := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
        Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2) - α • p.1.1.2
      Integrable (fun p => nsq (R p)) (ν.prod (gam n 1)) ∧
        (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂(ν.prod (gam n 1))) ≤ u) :
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    (1 / (n : ℝ)) * cmi (ν.prod (gam n 1)) (fun p => p.1.1.1.1) D (fun p => p.1.1.2) ≤
      (1 / 2 : ℝ) * Real.log (u / b ^ 2) := by
  let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
  let ζ := ν.prod (gam n 1)
  let Ω := ((Fin M × Fin K) × V n) × V n
  let W (p : Ω) := p.1.1.1
  let Z (p : Ω) := p.1.2
  let X (p : Ω) := c.x (W p)
  let A (p : Ω) := b⁻¹ • (Real.sqrt S13 • X p + a • p.2 - α • Z p)
  let U (p : Ω × V n) := A p.1 + p.2
  let D (p : Ω × V n) := Real.sqrt S13 • X p.1 + (a • p.1.2 + b • p.2)
  let R (p : Ω × V n) := D p - α • Z p.1
  have hW : Measurable W := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hZ : Measurable Z := measurable_snd.comp measurable_fst
  have hX : Measurable X := (measurable_of_finite c.x).comp hW
  have hA : Measurable A := (measurable_const (a := b⁻¹)).smul <|
    (((measurable_const (a := Real.sqrt S13)).smul hX).add
      ((measurable_const (a := a)).smul measurable_snd)).sub ((measurable_const (a := α)).smul hZ)
  have hU : Measurable U := (hA.comp measurable_fst).add measurable_snd
  have hUR (p : Ω × V n) : U p = b⁻¹ • R p := by
    dsimp [U, A, R, D]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
    abel
  have hRecover (p : Ω × V n) : b • U p + α • Z p.1 = D p := by
    rw [hUR p, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    simp [R]
  have iR : Integrable (fun p => nsq (R p)) ζ := hPower.1
  have iU : Integrable (fun p => nsq (U p)) ζ := by
    simp_rw [hUR, nsq_smul]
    exact iR.const_mul (b⁻¹ ^ 2)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have eR : (∫ p, nsq (R p) ∂ζ) ≤ (n : ℝ) * u := by
    have h : (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂ζ) ≤ u := hPower.2
    rw [one_div, inv_mul_eq_div] at h
    exact ((div_le_iff₀ hn').mp h).trans_eq (mul_comm _ _)
  have eU : (∫ p, nsq (U p) ∂ζ) ≤ (n : ℝ) * (u / b ^ 2) := by
    simp_rw [hUR, nsq_smul, integral_const_mul, inv_pow, inv_mul_eq_div]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right eR (sq_nonneg b)
  have hInfo := cmi_le_log_gaussian_output_power hW hZ hA (div_pos hu (pow_pos hb 2)) iU eU
  have hData := cmi_le_of_comp (μ := ζ) (hW.comp measurable_fst) hU (hZ.comp measurable_fst)
    (g := fun p : V n × V n => b • p.1 + α • p.2)
    (((measurable_const (a := b)).smul measurable_fst).add ((measurable_const (a := α)).smul measurable_snd))
  change cmi ζ (W ∘ Prod.fst) (fun p => b • U p + α • Z p.1) (Z ∘ Prod.fst) ≤ _ at hData
  simp_rw [hRecover] at hData
  change (1 / (n : ℝ)) * cmi ζ (W ∘ Prod.fst) D (Z ∘ Prod.fst) ≤ _
  calc
    _ ≤ (1 / (n : ℝ)) * ((n : ℝ) / 2 * Real.log (u / b ^ 2)) :=
      mul_le_mul_of_nonneg_left (hData.trans hInfo) (by positivity)
    _ = _ := by field_simp [hn'.ne']

/-- The conditional destination information on the Gaussian extension is bounded by the
ratio of a residual power bound and the variance of the fresh Gaussian noise. -/
theorem relayAuxiliaryConditionalInformation_le [NeZero M] (hn : 0 < n)
    (S12 S13 α a b : ℝ) (hb : 0 < b)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (u : ℝ) (hu : 0 < u)
    (hPower :
      let ρ := (codeLaw n M).map (fun p => (p.1, c.J S12 p))
      let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
      let R := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
        Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2) - α • p.1.1.2
      Integrable (fun p => nsq (R p)) (ν.prod (gam n 1)) ∧
        (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂(ν.prod (gam n 1))) ≤ u) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    (1 / (n : ℝ)) * cmi (ν.prod (gam n 1)) (fun p => p.1.1.1.1) D (fun p => p.1.1.2) ≤
      (1 / 2 : ℝ) * Real.log (u / b ^ 2) :=
  c.relayAuxiliaryConditionalInformation_le_of_stateLaw hn _ S12 S13 α a b hb η u hu hPower

private theorem mi_congr_joint_law {Ω Γ Ω' O ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Ω'] [MeasurableSpace O]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : Ω → Γ} {U : Ω' → Γ} {W : Γ → ι} {Z : Γ → O}
    (hT : Measurable T) (hU : Measurable U) (hW : Measurable W) (hZ : Measurable Z)
    (hLaw : μ.map T = ν.map U) : mi μ (W ∘ T) (Z ∘ T) = mi ν (W ∘ U) (Z ∘ U) := by
  have hTransport (P Q : Measure Γ) [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : P = Q) :
      mi P W Z = mi Q W Z := by subst Q; rfl
  exact (mi_pullback hT hW hZ).trans ((hTransport _ _ hLaw).trans (mi_pullback hU hW hZ).symm)

private theorem relayAuxiliaryRelayInformation_eq_of_jointLaw [NeZero M] [NeZero K]
    (μ : Measure (Fin M × V n × V n)) [IsProbabilityMeasure μ] (S : ℝ)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hRelayLaw : μ.map (fun p => ((p.1, c.J S p), c.Z S p)) =
      (μ.map (fun p => (p.1, c.J S p))) ⊗ₘ c.relaySliceKernel S) :
    let ρ := μ.map (fun ω => (ω.1, c.J S ω))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S) ⊗ₘ η
    mi (ν.prod (gam n 1)) (fun ω => ω.1.1.1.1) (fun ω => ω.1.1.2) =
      mi μ Prod.fst (c.Z S) := by
  let ρ := μ.map (fun ω => (ω.1, c.J S ω))
  let κ := c.relaySliceKernel S
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let ζ := ν.prod (gam n 1)
  let T (ω : (((Fin M × Fin K) × V n) × V n) × V n) := ω.1.1
  let Q (ω : Fin M × V n × V n) := ((ω.1, c.J S ω), c.Z S ω)
  let label (q : (Fin M × Fin K) × V n) := q.1.1
  have hT : Measurable T := measurable_fst.comp measurable_fst
  have hQ : Measurable Q := (measurable_fst.prodMk (c.measurable_J S)).prodMk (c.measurable_Z S)
  have hLabel : Measurable label := measurable_fst.comp measurable_fst
  have hRelay : ζ.map T = μ.map Q := by
    change ζ.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,
      show ζ.map Prod.fst = ν by dsimp [ζ]; rw [Measure.map_fst_prod]; simp,
      show ν.map Prod.fst = ρ ⊗ₘ κ from Measure.fst_compProd _ _]
    exact hRelayLaw.symm
  change mi ζ (label ∘ T) (Prod.snd ∘ T) = mi μ (label ∘ Q) (Prod.snd ∘ Q)
  exact mi_congr_joint_law hT hQ hLabel measurable_snd hRelay

/-- The operational rate is bounded by the relay AWGN capacity plus the conditional
information supplied by the auxiliary destination. -/
theorem rateMI_le_auxiliary_conditional_of_jointLaws [NeZero M] [NeZero K]
    (μ : Measure (Fin M × V n × V n)) [IsProbabilityMeasure μ] (p : RelayParams)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂(μ.map (fun ω => (ω.1, c.J p.S12 ω))),
      (c.relaySliceKernel p.S12 f).bind (fun v => η (f, v)) = gam n 1)
    (hRelayLaw : μ.map (fun ω => ((ω.1, c.J p.S12 ω), c.Z p.S12 ω)) =
      (μ.map (fun ω => (ω.1, c.J p.S12 ω))) ⊗ₘ c.relaySliceKernel p.S12)
    (hDestLaw : μ.map (fun ω => ((ω.1, c.J p.S12 ω), ω.2.2)) =
      (μ.map (fun ω => (ω.1, c.J p.S12 ω))).prod (gam n 1))
    (hCap : (1 / (n : ℝ)) * mi μ Prod.fst (c.Z p.S12) ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12)) :
    let ρ := μ.map (fun ω => (ω.1, c.J p.S12 ω))
    let ν := (ρ ⊗ₘ c.relaySliceKernel p.S12) ⊗ₘ η
    let D := fun ω : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt p.S13 • c.x ω.1.1.1.1 + (a • ω.1.2 + b • ω.2)
    (1 / (n : ℝ)) * mi μ Prod.fst (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)) ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) +
      (1 / (n : ℝ)) * cmi (ν.prod (gam n 1)) (fun ω => ω.1.1.1.1) D (fun ω => ω.1.1.2) := by
  let ρ := μ.map (fun ω => (ω.1, c.J p.S12 ω))
  let κ := c.relaySliceKernel p.S12
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let ζ := ν.prod (gam n 1)
  let Ω := ((Fin M × Fin K) × V n) × V n
  let W (ω : Ω × V n) := ω.1.1.1.1
  let Z (ω : Ω × V n) := ω.1.1.2
  let D (ω : Ω × V n) := Real.sqrt p.S13 • c.x (W ω) + (a • ω.1.2 + b • ω.2)
  have hW : Measurable W := measurable_fst.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hZ : Measurable Z := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hD : Measurable D :=
    ((measurable_const (a := Real.sqrt p.S13)).smul ((measurable_of_finite c.x).comp hW)).add
      (((measurable_const (a := a)).smul (measurable_snd.comp measurable_fst)).add
        ((measurable_const (a := b)).smul measurable_snd))
  have hMIZ : mi ζ W Z = mi μ Prod.fst (c.Z p.S12) :=
    c.relayAuxiliaryRelayInformation_eq_of_jointLaw μ p.S12 η hRelayLaw
  have hMIZBound : (1 / (n : ℝ)) * mi ζ W Z ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) := by
    rw [hMIZ]
    exact hCap
  have hRate : (1 / (n : ℝ)) * mi μ Prod.fst (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)) ≤ (1 / (n : ℝ)) * mi ζ W (fun ω => (Z ω, D ω)) :=
    c.rateMI_le_auxiliary_observations_of_jointLaws μ p.S12 p.S13 a b hab η hLaw hRelayLaw hDestLaw
  have hOrder : mi ζ W (fun ω => (Z ω, D ω)) ≤ mi ζ W (fun ω => (D ω, Z ω)) := by
    unfold mi
    have h := condEnt_le_comp (μ := ζ) (g := Prod.swap) hW (hD.prodMk hZ) measurable_swap
    change condEnt ζ W (fun ω => (D ω, Z ω)) ≤ condEnt ζ W (fun ω => (Z ω, D ω)) at h
    exact sub_le_sub_left h _
  change (1 / (n : ℝ)) * mi μ Prod.fst (fun ω => (c.Y p.S13 ω, c.J p.S12 ω)) ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) + (1 / (n : ℝ)) * cmi ζ W D Z
  calc
    _ ≤ (1 / (n : ℝ)) * mi ζ W (fun ω => (D ω, Z ω)) :=
      hRate.trans (mul_le_mul_of_nonneg_left hOrder (by positivity))
    _ = (1 / (n : ℝ)) * mi ζ W Z + (1 / (n : ℝ)) * cmi ζ W D Z := by
      rw [mi_chain_rule W D Z, mul_add]
    _ ≤ _ := add_le_add hMIZBound le_rfl

/-- The operational rate is bounded by the relay AWGN capacity plus the conditional
information supplied by the auxiliary destination. -/
theorem rateMI_le_auxiliary_conditional [NeZero M] [NeZero K] (p : RelayParams) (hn : 0 < n)
    (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun ω => (ω.1, c.J p.S12 ω))),
      (c.relaySliceKernel p.S12 f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun ω => (ω.1, c.J p.S12 ω))
    let ν := (ρ ⊗ₘ c.relaySliceKernel p.S12) ⊗ₘ η
    let D := fun ω : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt p.S13 • c.x ω.1.1.1.1 + (a • ω.1.2 + b • ω.2)
    c.rateMI p.S12 p.S13 ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) +
      (1 / (n : ℝ)) * cmi (ν.prod (gam n 1)) (fun ω => ω.1.1.1.1) D (fun ω => ω.1.1.2) :=
  c.rateMI_le_auxiliary_conditional_of_jointLaws (codeLaw n M) p a b hab η hLaw
    (c.relaySlice_jointLaw p.S12) (c.relayState_destinationNoise_jointLaw p.S12)
    (c.relay_mi_le_awgn hn p.h12.le)

/-- The residual variance bound is positive for any normalized correlation at most one. -/
theorem auxiliaryResidualPower_pos (p : RelayParams) {r : ℝ} (hr : r ≤ 1) :
    0 < p.V0 - 2 * p.alpha * p.rho * r := by
  have ht : 0 < 1 - p.rho ^ 2 := by nlinarith [p.rho_pos, p.rho_lt_one]
  have hCoeff : 0 < 2 * p.alpha * p.rho := mul_pos (mul_pos (by norm_num) p.alpha_pos) p.rho_pos
  have hCross := mul_le_mul_of_nonneg_left hr hCoeff.le
  unfold RelayParams.V0
  nlinarith [sq_nonneg (Real.sqrt p.S13 - p.alpha * Real.sqrt p.S12), sq_nonneg (p.alpha - p.rho)]

/-- Every attainable operational correlation obeys the auxiliary receiver rate bound. -/
theorem rateMI_le_auxiliary_power [NeZero M] [NeZero K] (p : RelayParams) (hn : 0 < n)
    {r : ℝ} (hr : r ∈ c.relayGaussianCorrelations p.S12) :
    c.rateMI p.S12 p.S13 ≤ (1 / 2 : ℝ) * Real.log
      ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * r) / (1 - p.rho ^ 2)) := by
  have hu := auxiliaryResidualPower_pos p (c.relayGaussianCorrelations_le_one p.S12 hr)
  obtain ⟨η, hη, hLaw, hrDef⟩ := hr
  let _ : IsMarkovKernel η := hη
  let b := Real.sqrt (1 - p.rho ^ 2)
  let u := p.V0 - 2 * p.alpha * p.rho * r
  have tPos : 0 < 1 - p.rho ^ 2 := by nlinarith [p.rho_pos, p.rho_lt_one]
  have hb : 0 < b := Real.sqrt_pos.mpr tPos
  have hbSq : b ^ 2 = 1 - p.rho ^ 2 := Real.sq_sqrt tPos.le
  have hab : p.rho ^ 2 + b ^ 2 = 1 := by rw [hbSq]; ring
  have hPower := c.relayAuxiliaryResidual_second_moment hn p.S12 p.S13 p.alpha p.rho b hab η hLaw
  have hInfo := c.relayAuxiliaryConditionalInformation_le hn p.S12 p.S13 p.alpha p.rho b hb η u hu
    ⟨hPower.1, by simpa only [u, RelayParams.V0, hrDef] using hPower.2⟩
  calc
    _ ≤ (1 / 2 : ℝ) * Real.log (1 + p.S12) + (1 / 2 : ℝ) * Real.log (u / b ^ 2) :=
      (c.rateMI_le_auxiliary_conditional p hn p.rho b hab η hLaw).trans (add_le_add le_rfl hInfo)
    _ = _ := by
      rw [← mul_add, ← Real.log_mul p.one_add_S12_pos.ne' (div_pos hu (pow_pos hb 2)).ne',
        ← mul_div_assoc, hbSq]

/-- Taking the supremum over the actual Gaussian coupling witnesses gives the upper
pinning inequality in Lemma 3. -/
theorem relayGaussianCorrelationSq_le_kMax [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (p : RelayParams) (hn : 0 < n) {ε : ℝ}
    (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13) :
    c.relayGaussianCorrelationSq p.S12 ≤ p.kMax ε := by
  have h12 := p.one_add_S12_pos
  have hDenom : 0 < 1 - p.rho ^ 2 := by nlinarith [p.rho_pos, p.rho_lt_one]
  have hCoeff : 0 < 2 * p.alpha * p.rho := mul_pos (mul_pos (by norm_num) p.alpha_pos) p.rho_pos
  have hBound : ∀ r ∈ c.relayGaussianCorrelations p.S12, r ≤ p.sqrtKMax ε := by
    intro r hr
    have hVar := auxiliaryResidualPower_pos p (c.relayGaussianCorrelations_le_one p.S12 hr)
    have hRate := hNear.trans (c.rateMI_le_auxiliary_power p hn hr)
    have hLog : 2 * (p.b - ε) ≤
        Real.log ((1 + p.S12) * (p.V0 - 2 * p.alpha * p.rho * r) / (1 - p.rho ^ 2)) := by linarith
    have hExp := Real.exp_le_exp.mpr hLog
    rw [Real.exp_log (div_pos (mul_pos h12 hVar) hDenom)] at hExp
    have hExp' := (le_div_iff₀ hDenom).mp hExp
    have hLower : Real.exp (2 * (p.b - ε)) * (1 - p.rho ^ 2) / (1 + p.S12) ≤
        p.V0 - 2 * p.alpha * p.rho * r := by
      rw [div_le_iff₀ h12]
      linarith
    unfold RelayParams.sqrtKMax
    rw [le_div_iff₀ hCoeff]
    linarith
  obtain ⟨r, hr, hLower⟩ := c.exists_relayGaussianCorrelation hCT hn p.S12
  have hSup : sSup (c.relayGaussianCorrelations p.S12) ≤ p.sqrtKMax ε :=
    csSup_le ⟨r, hr⟩ hBound
  have hNonneg : 0 ≤ sSup (c.relayGaussianCorrelations p.S12) :=
    (Real.exp_pos _).le.trans (hLower.trans (le_csSup (c.relayGaussianCorrelations_bddAbove p.S12) hr))
  unfold RelayCode.relayGaussianCorrelationSq RelayParams.kMax
  exact pow_le_pow_left₀ hNonneg hSup 2

/-- All pinning estimates for an operational code with uniformly distributed labels. -/
theorem pinning_on_code [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2) (p : RelayParams)
    (hn : 0 < n) {ε : ℝ} (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ c.rateMI p.S12 p.S13) :
    let d := Real.exp (-2 * (condEnt (codeLaw n M) (c.J p.S12) Prod.fst / (n : ℝ)))
    let k := c.relayGaussianCorrelationSq p.S12
    c.relaySliceEntropy p.S12 / (n : ℝ) = (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * d) ∧
    p.dMin ε ≤ d ∧ d ≤ k ∧ k ≤ min 1 (p.kMax ε) ∧
    ((1 / 2 : ℝ) * Real.log (1 + p.S13) - ε - (1 / 2 : ℝ) * Real.log (p.kMax ε / p.a) ≤
      (1 / (n : ℝ)) * cmi (codeLaw n M) Prod.fst (c.Y p.S13) (c.J p.S12)) ∧
    (1 / (n : ℝ)) * cmi (codeLaw n M) Prod.fst (c.Z p.S12) (c.J p.S12) ≤ p.U0 + ε := by
  have hk := c.relayGaussianCorrelationSq_le_kMax hCT p hn hNear
  exact ⟨c.relaySliceEntropy_normalized hn p.S12, c.relay_entropyPower_ge_dMin p hn hK hNear,
    c.relayGaussianCorrelationSq_ge hCT hn p.S12,
    le_min (c.relayGaussianCorrelationSq_le_one hCT hn p.S12) hk,
    c.destination_cmi_ge_of_correlation_bound p hCT hn hK hNear hk, c.relay_cmi_le_U0_add p hn hNear⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
