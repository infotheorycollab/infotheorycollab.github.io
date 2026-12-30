import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedChannel
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayConditionalAwgnMixture
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelaySyntheticInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.TrialGaussian
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.MainTheorems
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProfile
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayRateCodeword

/-! The Gaussian trial decoder applied to the physical emulation. -/

open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem cmi_congr_measure {Ω I O J : Type*} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSpace O] [MeasurableSpace J] [Fintype I] [Nonempty I]
    [DiscreteMeasurableSpace I] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ = ν) (X : Ω → I) (Y : Ω → O) (Z : Ω → J) : cmi μ X Y Z = cmi ν X Y Z := by
  subst ν
  rfl

/-- A conditionally centered Gaussian emulation error is orthogonal to the
input and makes the Gaussian trial-decoder bound applicable. -/
theorem relayTrial_of_centered {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n M K : ℕ} [NeZero M] [NeZero K]
    (hn : 0 < n) {ξ : Ω → F} (hξ : Measurable ξ) {W : F → Fin M} (hW : Measurable W)
    {J : F → Fin K} (hJ : Measurable J) {G Uhat : Ω → V n} (hG : Measurable G)
    (hHat : Measurable Uhat) (hGMap : μ.map G = gam n 1) (hIndep : IndepFun ξ G μ)
    (x : Fin M → V n) (hPow : ∀ a, nsq (x a) ≤ (n : ℝ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (iErr : let U (p : Ω) := Real.sqrt γ • x (W (ξ p)) + G p
      Integrable (fun p => nsq (Uhat p - U p)) μ)
    (hCentered : let U (p : Ω) := Real.sqrt γ • x (W (ξ p)) + G p
      μ[fun p => (WithLp.toLp 2 (Uhat p - U p) : EuclideanSpace ℝ (Fin n)) |
        MeasurableSpace.comap ξ inferInstance] =ᵐ[μ] 0) :
    let U (p : Ω) := Real.sqrt γ • x (W (ξ p)) + G p
    (1 / (n : ℝ)) * cmi μ (W ∘ ξ) U (J ∘ ξ) - Real.sqrt γ *
      Real.sqrt ((1 / (n : ℝ)) * ∫ p, nsq (Uhat p - U p) ∂μ) ≤
      (1 / (n : ℝ)) * cmi μ (W ∘ ξ) Uhat (J ∘ ξ) := by
  let X := x ∘ W ∘ ξ
  let signal (p : Ω) := Real.sqrt γ • X p
  let U (p : Ω) := signal p + G p
  have hx : Measurable (x ∘ W) := (measurable_of_finite x).comp hW
  have hX : Measurable X := hx.comp hξ
  have hSig : Measurable signal := (measurable_const (a := Real.sqrt γ)).smul hX
  have hU : Measurable U := hSig.add hG
  have hE : Measurable (fun p => Uhat p - U p) := hHat.sub hU
  have iX : Integrable (fun p => nsq (X p)) μ := by
    refine (integrable_const (n : ℝ)).mono' (measurable_nsq.comp hX).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    exact hPow (W (ξ p))
  have iSignal : Integrable (fun p => nsq (signal p)) μ := by
    simp_rw [signal, nsq_smul]
    exact iX.const_mul ((Real.sqrt γ) ^ 2)
  have iG : Integrable (fun p => nsq (G p)) μ :=
    (integrable_map_measure measurable_nsq.aestronglyMeasurable hG.aemeasurable).1
      (hGMap.symm ▸ integrable_nsq_gam_one)
  have iU : Integrable (fun p => nsq (U p)) μ := integrable_square_add hSig hG iSignal iG
  have iHat : Integrable (fun p => nsq (Uhat p)) μ :=
    (integrable_square_add hE hU iErr iU).congr (ae_of_all _ fun p =>
      congrArg nsq (sub_add_cancel (Uhat p) (U p)))
  have hOrth : (∫ p, dot (X p) (Uhat p - U p) ∂μ) = 0 :=
    relayEmulated_orthogonal_input hξ.comap_le hE (hx.comp (comap_measurable ξ)) iErr iX hCentered
  have hInd : IndepFun (fun p => (W (ξ p), J (ξ p))) G μ :=
    hIndep.comp (hW.prodMk hJ) measurable_id
  exact lemma_8_trial_decoder_gaussian hn (hW.comp hξ) (hJ.comp hξ) hG hHat hInd hGMap
    x hPow hγ iHat hOrth

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

set_option maxHeartbeats 850000 in
/-- Proposition 1 with the operational Gaussian laws and mutual informations
for distinct codewords. Every finite input law has this representation. -/
theorem relayPerSnrTest_on_codewords [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hIM : VectorIMMSE) (p : RelayParams) (hn : 0 < n) (hinj : Function.Injective c.x)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] {ε : ℝ} (hε : 0 ≤ ε)
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.priorRateMI π p.S12 p.S13)
    {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) :
    let m := c.relayProbeMeanRisk_prior p.S12 t π
    let κ := c.compressed.relayProbeKappa p.S12 t (π.map c.compressedLabel)
    p.Phi (m + w) w ≤ p.beta ε + Real.sqrt (2 * p.S12 * (m + w) * (1 + m / w) * κ) := by
  let Ω₀ := Fin M × V n × V n
  let Ω₁ := Ω₀ × V n
  let Ω := Ω₁ × V n
  let F := (Set.range c.x × Fin K) × V n
  let ν := priorLaw n π
  let μ := relaySyntheticLaw n π
  let S := p.S12
  let m := c.relayProbeMeanRisk_prior S t π
  let q := m + w
  let κ := c.compressed.relayProbeKappa S t (π.map c.compressedLabel)
  let r := 1 / (n : ℝ)
  let W₀ : Ω₀ → Fin M := Prod.fst
  let J₀ := c.J S
  let Y₀ := c.Y p.S13
  let Z₀ := c.Z S
  let G₀ (a : Ω₀) := a.2.2
  let A₁ (a : Ω₁) := c.relayProbe S t a.1
  let B₁ := c.relaySyntheticB S w
  let AB₁ (a : Ω₁) := (A₁ a, B₁ a)
  let ξ₁ (a : Ω₁) : F := (c.actualCodewordState S a.1, A₁ a)
  let obs := c.relaySyntheticObserved S t w
  let T (a : Ω) := a.1.1
  let ξ := ξ₁ ∘ (Prod.fst : Ω → Ω₁)
  let W := W₀ ∘ T
  let J := J₀ ∘ T
  let G : Ω → V n := Prod.snd
  let AB := AB₁ ∘ (Prod.fst : Ω → Ω₁)
  haveI : IsProbabilityMeasure μ := inferInstanceAs
    (IsProbabilityMeasure ((priorLaw n π).prod (gam n 1)))
  have hS : 0 ≤ S := p.h12.le
  have hW₀ : Measurable W₀ := measurable_fst
  have hJ₀ : Measurable J₀ := c.measurable_J S
  have hY₀ : Measurable Y₀ := c.measurable_Y p.S13
  have hZ₀ : Measurable Z₀ := c.measurable_Z S
  have hG₀ : Measurable G₀ := measurable_snd.comp measurable_snd
  have hA₁ : Measurable A₁ := (((measurable_const (a := Real.sqrt t)).smul hZ₀).add
    (measurable_snd.comp measurable_snd)).comp measurable_fst
  have hB₁ : Measurable B₁ := c.measurable_relaySyntheticB S w
  have hAB₁ : Measurable AB₁ := hA₁.prodMk hB₁
  have hξ₁ : Measurable ξ₁ := ((c.measurable_actualCodewordState S).comp measurable_fst).prodMk hA₁
  have hξ : Measurable ξ := hξ₁.comp measurable_fst
  have hObs : Measurable obs := c.measurable_relaySyntheticObserved S t w
  have hm : 0 ≤ m := mul_nonneg (by positivity) (integral_nonneg fun _ => nsq_nonneg _)
  have hSNR : 0 ≤ q * S := mul_nonneg (add_nonneg hm hw.le) hS
  have hκ : 0 ≤ κ := (c.compressed.relayProbeKappa_identity hn c.compressed_injective S t
    (π.map c.compressedLabel)).1
  obtain ⟨η, hη, θhat, hHat, _, hProj, hFresh, iErr, hCentered, hEmul⟩ :=
    c.relayEmulated_channel hCT hn hS t hw π
  letI := hη
  let P := μ ⊗ₘ η
  let U (a : Ω) := Real.sqrt (q * S) • c.x (W a) + G a
  let Uhat (a : Ω) := (1 / Real.sqrt q) • (B₁ a.1 - θhat (obs a.1))
  have hHatMeas : Measurable Uhat := (measurable_const (a := 1 / Real.sqrt q)).smul
    ((hB₁.comp measurable_fst).sub (hHat.comp (hObs.comp measurable_fst)))
  have hP₁ : MeasurePreserving (Prod.fst : Ω → Ω₁) P μ := ⟨measurable_fst, hProj⟩
  have hP₀ : MeasurePreserving (Prod.fst : Ω₁ → Ω₀) μ ν :=
    ⟨measurable_fst, (relaySyntheticLaw_extension π).1⟩
  have hPT : MeasurePreserving T P ν := hP₀.comp hP₁
  have hW : Measurable W := hW₀.comp hPT.measurable
  have hJ : Measurable J := hJ₀.comp hPT.measurable
  have hAB : Measurable AB := hAB₁.comp measurable_fst
  have hG : Measurable G := measurable_snd
  have hFresh' : P.map (fun a : Ω => (ξ a, G a)) = (μ.map ξ₁).prod (gam n 1) := hFresh
  have hGMap : P.map G = gam n 1 := by
    have h := congrArg (fun L : Measure (F × V n) => L.map Prod.snd) hFresh'
    rw [Measure.map_map measurable_snd (hξ.prodMk hG)] at h
    haveI : IsProbabilityMeasure (μ.map ξ₁) :=
      (Measure.isProbabilityMeasure_map_iff hξ₁.aemeasurable).2 inferInstance
    simpa only [Measure.map_snd_prod, measure_univ, one_smul, Function.comp_def] using h
  have hState : P.map ξ = μ.map ξ₁ := by
    change P.map (ξ₁ ∘ Prod.fst) = _
    rw [← Measure.map_map hξ₁ measurable_fst, hProj]
  have hInd : IndepFun ξ G P :=
    (indepFun_iff_map_prod_eq_prod_map_map hξ.aemeasurable hG.aemeasurable).2 (by
      rw [hGMap, hState]
      exact hFresh)
  let e := Equiv.ofInjective c.x hinj
  let msg (f : F) := e.symm f.1.1
  let idx (f : F) := f.1.2
  have hMsg : Measurable msg := (measurable_of_finite e.symm).comp (measurable_fst.comp measurable_fst)
  have hIdx : Measurable idx := measurable_snd.comp measurable_fst
  have hMsgEq : msg ∘ ξ = W := by
    funext a
    exact e.symm_apply_apply (W a)
  have hMsgAt (a : Ω) : msg (ξ a) = W a := congrFun hMsgEq a
  have hIdxEq : idx ∘ ξ = J := rfl
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let Umsg (a : Ω) := Real.sqrt (q * S) • c.x (msg (ξ a)) + G a
  have hUmsg : Umsg = U := by
    funext a
    change Real.sqrt (q * S) • c.x (msg (ξ a)) + G a = _
    rw [hMsgAt] <;> rfl
  have iTrial : Integrable (fun a => nsq (Uhat a - Umsg a)) P := by
    rw [hUmsg]
    exact iErr
  have hTrialMean : P[fun a => enc (Uhat a - Umsg a) | MeasurableSpace.comap ξ inferInstance] =ᵐ[P] 0 := by
    rw [hUmsg]
    exact hCentered
  have hTrial := relayTrial_of_centered hn hξ hMsg hIdx hG hHatMeas hGMap hInd c.x c.hpow
    hSNR iTrial hTrialMean
  change r * cmi P (msg ∘ ξ) (fun a => Real.sqrt (q * S) • c.x ((msg ∘ ξ) a) + G a) (idx ∘ ξ) -
    Real.sqrt (q * S) * Real.sqrt ((1 / (n : ℝ)) *
      ∫ a, nsq (Uhat a - (Real.sqrt (q * S) • c.x ((msg ∘ ξ) a) + G a)) ∂P) ≤
    r * cmi P (msg ∘ ξ) Uhat (idx ∘ ξ) at hTrial
  rw [hMsgEq, hIdxEq] at hTrial
  have hIndP : IndepFun (fun a => (J a, W a)) G P := by
    have h := hInd.comp (hIdx.prodMk hMsg) measurable_id
    change IndepFun (fun a => ((idx ∘ ξ) a, (msg ∘ ξ) a)) G P at h
    rwa [hMsgEq, hIdxEq] at h
  have hLaw₀ := c.relayState_destinationNoise_jointLaw_prior S π
  have hGMap₀ : ν.map G₀ = gam n 1 := by
    have h := congrArg (fun L : Measure ((Fin M × Fin K) × V n) => L.map Prod.snd) hLaw₀
    rw [Measure.map_map measurable_snd ((hW₀.prodMk hJ₀).prodMk hG₀)] at h
    haveI : IsProbabilityMeasure (ν.map (fun a => (W₀ a, J₀ a))) :=
      (Measure.isProbabilityMeasure_map_iff (hW₀.prodMk hJ₀).aemeasurable).2 inferInstance
    simpa only [Measure.map_snd_prod, measure_univ, one_smul, Function.comp_def] using h
  have hInd₀' : IndepFun (fun a => (W₀ a, J₀ a)) G₀ ν :=
    (indepFun_iff_map_prod_eq_prod_map_map (hW₀.prodMk hJ₀).aemeasurable hG₀.aemeasurable).2
      (by rw [hGMap₀]; exact hLaw₀)
  have hInd₀ : IndepFun (fun a => (J₀ a, W₀ a)) G₀ ν := hInd₀'.comp measurable_swap measurable_id
  have hJoint : P.map (fun a => (J a, W a)) = ν.map (fun a => (J₀ a, W₀ a)) := by
    change P.map ((fun a => (J₀ a, W₀ a)) ∘ T) = _
    rw [← Measure.map_map (hJ₀.prodMk hW₀) hPT.measurable, hPT.map_eq]
  have hDef := conditionalGaussian_deficit_compare hIM hn P ν hJ hJ₀ hW hW₀ hG hG₀
    hIndP hInd₀ hGMap hGMap₀ hJoint c.x hinj c.hpow hSNR p.h13.le
  have hPin := c.pinning_on_prior π hCT p hn hε hK hNear
  obtain ⟨_, _, _, _, hPinY, hPinZ⟩ := hPin
  let C (a : (V n × V n) × Fin K) := ((1 / Real.sqrt q) •
    (a.1.2 - θhat (a.2, a.1.1, a.1.2)), a.2)
  have hC : Measurable C := by
    have hP : Measurable (fun a : (V n × V n) × Fin K => (a.2, a.1.1, a.1.2)) :=
      measurable_snd.prodMk measurable_fst
    exact ((measurable_const (a := 1 / Real.sqrt q)).smul
      ((measurable_snd.comp measurable_fst).sub (hHat.comp hP))).prodMk measurable_snd
  have hDP : r * cmi P W Uhat J ≤ r * cmi P W AB J := by
    have h := condEnt_le_comp (μ := P) hW (hAB.prodMk hJ) hC
    change condEnt P W (fun a => (AB a, J a)) ≤ condEnt P W (fun a => (Uhat a, J a)) at h
    unfold cmi
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)
  let W₁ : Ω₁ → Fin M := W₀ ∘ Prod.fst
  let J₁ : Ω₁ → Fin K := J₀ ∘ Prod.fst
  let Z₁ : Ω₁ → V n := Z₀ ∘ Prod.fst
  have hW₁ : Measurable W₁ := hW₀.comp measurable_fst
  have hJ₁ : Measurable J₁ := hJ₀.comp measurable_fst
  have hABPull : cmi P W AB J = cmi μ W₁ AB₁ J₁ := by
    have h := condEnt_pushforward_sample P measurable_fst hJ₁ hW₁
    have h' := condEnt_pushforward_sample P measurable_fst (hAB₁.prodMk hJ₁) hW₁
    have hPull : cmi (P.map Prod.fst) W₁ AB₁ J₁ = cmi P W AB J :=
      congrArg₂ (fun a b : ℝ => a - b) h h'
    exact hPull.symm.trans (cmi_congr_measure hProj W₁ AB₁ J₁)
  have hZPull : cmi μ W₁ Z₁ J₁ = cmi ν W₀ Z₀ J₀ := by
    have h := condEnt_pushforward_sample μ measurable_fst hJ₀ hW₀
    have h' := condEnt_pushforward_sample μ measurable_fst (hZ₀.prodMk hJ₀) hW₀
    have hPull : cmi (μ.map Prod.fst) W₀ Z₀ J₀ = cmi μ W₁ Z₁ J₁ :=
      congrArg₂ (fun a b : ℝ => a - b) h h'
    exact hPull.symm.trans (cmi_congr_measure hP₀.map_eq W₀ Z₀ J₀)
  have hCost := c.relaySynthetic_information_cost hS t hw hn π
  have hRelabel {B : Type} [MeasurableSpace B] {Y : Ω₁ → B} (hY : Measurable Y) :
      cmi μ (c.codewordLabel ∘ W₁) Y J₁ = cmi μ W₁ Y J₁ := by
    have hFirst := condEnt_equiv_finite (μ := μ) hW₁ hJ₁ e
    have hJoint := condEnt_equiv_finite (μ := μ) hW₁ (hY.prodMk hJ₁) e
    exact congrArg₂ (fun a b : ℝ => a - b) hFirst hJoint
  change r * cmi μ (c.codewordLabel ∘ W₁) AB₁ J₁ ≤
    r * cmi μ (c.codewordLabel ∘ W₁) Z₁ J₁ + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) at hCost
  have hCostPull : r * cmi P W AB J ≤
      r * cmi ν W₀ Z₀ J₀ + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) := calc
    r * cmi P W AB J = r * cmi μ (c.codewordLabel ∘ W₁) AB₁ J₁ :=
      congrArg (fun a : ℝ => r * a) (hABPull.trans (hRelabel hAB₁).symm)
    _ ≤ r * cmi μ (c.codewordLabel ∘ W₁) Z₁ J₁ + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) :=
      hCost
    _ = r * cmi ν W₀ Z₀ J₀ + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)) :=
      congrArg (fun a : ℝ => r * a + (1 / 2 : ℝ) * Real.log (1 + w * S / (1 + S)))
        ((hRelabel (show Measurable Z₁ from hZ₀.comp measurable_fst)).trans hZPull)
  exact proposition_1 p hε hm hw hκ hDP hTrial hEmul hDef hPinY hPinZ hCostPull

/-- On an injective codebook, compressing the message enumeration a second time
leaves the probe divergence unchanged. -/
theorem compressed_relayProbeKappa_of_injective [NeZero M] [NeZero K]
    (hn : 0 < n) (hinj : Function.Injective c.x) (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    c.compressed.relayProbeKappa S t (π.map c.compressedLabel) = c.relayProbeKappa S t π := by
  let μ := priorLaw n π
  let e : Fin M ≃ᵐ Set.range c.x := {
    toEquiv := Equiv.ofInjective c.x hinj
    measurable_toFun := measurable_of_finite _
    measurable_invFun := measurable_of_finite _
  }
  have hEnt : condEnt μ (c.J S) (c.codewordLabel ∘ Prod.fst) = condEnt μ (c.J S) Prod.fst :=
    condEnt_relabel_observation (c.measurable_J S) measurable_fst e
  have hE := c.compressed_relayProbeInitialEntropyPower S π
  rw [hEnt] at hE
  have hL := c.compressed_relayProbeInformation S t π
  have hm := c.compressed_relayProbeMeanRisk S t π
  have hκ₀ := (c.relayProbeKappa_identity hn hinj S t π).2.1
  have hκ₁ := (c.compressed.relayProbeKappa_identity hn c.compressed_injective S t
    (π.map c.compressedLabel)).2.1
  change c.compressed.relayProbeKappa S t (π.map c.compressedLabel) = _ at hκ₁
  change c.relayProbeKappa S t π = _ at hκ₀
  rw [hκ₁, hκ₀, hL, hm, hE] <;> rfl

/-- Proposition 1 for every original code, using the exact normalized mutual
information of the transmitted vector. -/
theorem relayPerSnrTest_actualCodewords [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hIM : VectorIMMSE) (p : RelayParams) (hn : 0 < n)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] {ε : ℝ} (hε : 0 ≤ ε)
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0))
    (hNear : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
      (fun z => (c.Y p.S13 z, c.J p.S12 z))) {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) :
    let m := c.relayProbeMeanRisk_prior p.S12 t π
    let κ := c.compressed.relayProbeKappa p.S12 t (π.map c.compressedLabel)
    p.Phi (m + w) w ≤ p.beta ε + Real.sqrt (2 * p.S12 * (m + w) * (1 + m / w) * κ) := by
  let π' := π.map c.compressedLabel
  have hNear' : p.b - ε ≤ c.compressed.priorRateMI π' p.S12 p.S13 := by
    rw [c.compressed_priorRateMI p.S12 p.S13 π]
    exact hNear
  have h := c.compressed.relayPerSnrTest_on_codewords hCT hIM p hn c.compressed_injective
    π' hε hK hNear' ht hw
  dsimp only at h ⊢
  rw [c.compressed.compressed_relayProbeKappa_of_injective hn c.compressed_injective p.S12 t π',
    c.compressed_relayProbeMeanRisk p.S12 t π] at h
  exact h

/-- The checked per-SNR test removes the last premise of the operational
stability-profile constructor for a near-extremizing relay code. -/
theorem relayCodeProfile_operational [NeZero M] [NeZero K] (hCT : ConditionalGaussianT2)
    (hIM : VectorIMMSE) (p : RelayParams) (hn : 0 < n)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] {ε : ℝ} (hε : 0 ≤ ε)
    (hK : (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0)) (hNear : p.b - ε ≤ c.priorRateMI π p.S12 p.S13) :
    Nonempty (CodeProfile p ε) := by
  have hNear' : p.b - ε ≤ (1 / (n : ℝ)) * mi (priorLaw n π) (c.codewordLabel ∘ Prod.fst)
      (fun z => (c.Y p.S13 z, c.J p.S12 z)) := by
    rw [← c.priorRateMI_eq_actualCodeword π p.S12 p.S13]
    exact hNear
  exact c.relayCodeProfile_of_perSnrTest hCT hIM p hn π hε hK hNear' fun _ _ ht hw =>
    c.relayPerSnrTest_actualCodewords hCT hIM p hn π hε hK hNear' ht hw

end RelayCode

/-- The SNR parameters cover every positive bit-pipe rate in the non-DF regime. -/
theorem relayParams_admit_bit_capacity (S12 S13 C0 : ℝ) (h12 : 0 < S12) (h13 : 0 < S13)
    (hC0 : 0 < C0)
    (hnonDF : let S23 := (2 : ℝ) ^ (2 * C0) - 1
      S12 < S13 + S23 + S13 * S23) :
    ∃ p : RelayParams, p.S12 = S12 ∧ p.S13 = S13 ∧
      p.S23 = (2 : ℝ) ^ (2 * C0) - 1 ∧ p.C0 = C0 := by
  let S23 := (2 : ℝ) ^ (2 * C0) - 1
  have hPow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < 2 * C0 by positivity)
  rw [Real.rpow_zero] at hPow
  let p : RelayParams := ⟨S12, S13, S23, h12, h13, sub_pos.mpr hPow, hnonDF⟩
  refine ⟨p, rfl, rfl, rfl, ?_⟩
  change (1 / 2 : ℝ) * Real.logb 2 (1 + ((2 : ℝ) ^ (2 * C0) - 1)) = C0
  rw [show (1 + ((2 : ℝ) ^ (2 * C0) - 1)) = (2 : ℝ) ^ (2 * C0) by ring,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  ring

private theorem priorRateMI_lt_of_no_profile (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE)
    (p : RelayParams) {ε : ℝ} (hε : 0 ≤ ε) (hEmpty : IsEmpty (CodeProfile p ε))
    {n M K : ℕ} [NeZero M] [NeZero K] (C : RelayCode n M K)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] (hn : 0 < n)
    (hK : (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0)) : C.priorRateMI π p.S12 p.S13 < p.b - ε := by
  have hRateUnits : (2 : ℝ) ^ ((n : ℝ) * p.C0) = Real.exp ((n : ℝ) * p.c0) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    unfold RelayParams.C0 RelayParams.c0 Real.logb
    field_simp [hlog2.ne']
  rw [hRateUnits] at hK
  exact lt_of_not_ge fun hNear => hEmpty.false (C.relayCodeProfile_operational hCT hIM p hn π hε hK hNear).some

/-- Theorem 1 with the operational code-to-profile bridge. All codes satisfy
the strict per-code information bound for every finite input prior. -/
theorem theorem_1_operational (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE) (p : RelayParams) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
        ∀ (π : Measure (Fin M)) [IsProbabilityMeasure π],
          0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) → C.priorRateMI π p.S12 p.S13 < p.b - ε₀) ∧
      Capacity p.S12 p.S13 p.C0 ≤ p.CEGN - ε₀ / Real.log 2 ∧
      Capacity p.S12 p.S13 p.C0 < p.CEGN := by
  obtain ⟨ε₀, hε₀, hEmpty⟩ := theorem_1_strict_gap p
  have hCode : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      0 < n → (K : ℝ) ≤ Real.exp ((n : ℝ) * p.c0) →
      p.b - ε₀ ≤ C.rateMI p.S12 p.S13 → Nonempty (CodeProfile p ε₀) := by
    intro _ M _ _ _ C hn hK hNear
    exact C.relayCodeProfile_operational hCT hIM p hn (unif (Fin M)) hε₀.le hK hNear
  have hCap := (capacity_bound_of_no_profile p hEmpty hCode).2
  have hRate : ∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      ∀ (π : Measure (Fin M)) [IsProbabilityMeasure π],
        0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) → C.priorRateMI π p.S12 p.S13 < p.b - ε₀ :=
    fun _ _ _ _ _ C π _ hn hK => priorRateMI_lt_of_no_profile hCT hIM p hε₀.le hEmpty C π hn hK
  exact ⟨ε₀, hε₀, hRate, hCap, hCap.trans_lt (sub_lt_self _ (div_pos hε₀ (Real.log_pos (by norm_num))))⟩

/-- The operational capacity implication of the finite bin certificates in
Theorem 2. The hypotheses are the inequalities checked for each table row. -/
theorem theorem_2_operational (hCT : ConditionalGaussianT2) (hIM : VectorIMMSE)
    (p : RelayParams) {ε : ℝ} (hε : 0 ≤ ε) {N : ℕ} (hN : 0 < N)
    (t : Fin (N + 1) → ℝ) (ht0 : t 0 = 0)
    (ht_mono : ∀ i : Fin N, t i.castSucc < t i.succ)
    (I : Finset (Fin N)) (w κ_bin Lplus : Fin N → ℝ)
    (hw_pos : ∀ i ∈ I, 0 < w i) (hκ_nn : ∀ i ∈ I, 0 ≤ κ_bin i)
    (hL_pos : ∀ i ∈ I, 0 < Lplus i)
    (hL_cert : ∀ i ∈ I, Lplus i = Real.log (1 + t i.succ) ∨
      p.kMax ε < Lplus i ^ 2 / t i.succ + p.dMin ε * Real.exp (-Lplus i))
    (hbin_check : ∀ i ∈ I,
      let s_minus := p.dMin ε * Real.exp (-Lplus i)
      let s_plus := min (1 / (1 + t i.castSucc))
        (p.kMax ε * Real.exp (2 * κ_bin i) / (1 + p.kMax ε * t i.castSucc))
      p.beta ε + Real.sqrt (2 * p.S12 * (s_plus + w i) * (1 + s_plus / w i) * κ_bin i) <
        p.Phi (s_minus + w i) (w i))
    (hsum_cert : p.kMax ε - p.dMin ε <
      ∑ i ∈ I, (t i.succ - t i.castSucc) * p.dMin ε ^ 2 * Real.exp (-2 * Lplus i) * transportG (κ_bin i)) :
    (∀ (n M K : ℕ) [NeZero M] [NeZero K] (C : RelayCode n M K),
      ∀ (π : Measure (Fin M)) [IsProbabilityMeasure π],
        0 < n → (K : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * p.C0) → C.priorRateMI π p.S12 p.S13 < p.b - ε) ∧
    Capacity p.S12 p.S13 p.C0 ≤ p.CEGN - ε / Real.log 2 := by
  have hEmpty := theorem_2_bin_reduction p hε hN t ht0 ht_mono I w κ_bin Lplus hw_pos hκ_nn hL_pos
    hL_cert hbin_check hsum_cert
  refine ⟨fun _ _ _ _ _ C π _ hn hK => priorRateMI_lt_of_no_profile hCT hIM p hε hEmpty C π hn hK, ?_⟩
  have hBound := capacity_bound_of_no_profile p hEmpty (fun _ M _ _ _ C hn hK hNear =>
    C.relayCodeProfile_operational hCT hIM p hn (unif (Fin M)) hε hK hNear)
  exact hBound.2

def benchmarkRelayParams : RelayParams :=
  ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The symmetric row of Theorem 2 uses the exact half-bit pipe and the
strengthened cutset value stated in the manuscript. -/
theorem benchmarkRelayParams_values :
    benchmarkRelayParams.C0 = 1 / 2 ∧
      benchmarkRelayParams.CEGN = (1 / 2 : ℝ) * Real.logb 2 (8 / 3) := by
  constructor
  · change (1 / 2 : ℝ) * Real.logb 2 (1 + 1) = 1 / 2
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.logb_self_eq_one (by norm_num), mul_one]
  · change (1 / 2 : ℝ) * Real.logb 2 (1 + 1 + 1 * (1 + 1) * 1 / ((1 + 1) * (1 + 1) - 1)) = _
    congr 2
    norm_num

/-- Corollary 1 from the cited achievable rate and the two certified endpoint
comparisons at the symmetric benchmark. The converse is supplied by the
benchmark specialization of `theorem_2_operational`. -/
theorem corollary_1_benchmark {R : ℝ} (hAch : R ≤ Capacity 1 1 (1 / 2))
    (hLower : (0.632871 : ℝ) ≤ R)
    (hConverse : Capacity benchmarkRelayParams.S12 benchmarkRelayParams.S13 benchmarkRelayParams.C0 ≤
      benchmarkRelayParams.CEGN - (0.0000238 : ℝ) / Real.log 2)
    (hUpper : (1 / 2 : ℝ) * Real.logb 2 (8 / 3) - (0.0000238 : ℝ) / Real.log 2 ≤ 0.7074845) :
    (0.632871 : ℝ) ≤ Capacity 1 1 (1 / 2) ∧ Capacity 1 1 (1 / 2) ≤ 0.7074845 := by
  rw [benchmarkRelayParams_values.1, benchmarkRelayParams_values.2] at hConverse
  exact ⟨hLower.trans hAch, hConverse.trans hUpper⟩

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
