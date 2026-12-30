import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalProjectionData
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.SyntheticAndTrial
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayGaussianMeanDivergence
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayEmulatedTransport
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayCodewordCompression
import Mathlib.Probability.ConditionalExpectation

/-! Conditional orthogonality and the squared error of the emulated output. -/

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- A measure-preserving projection to the original experiment preserves the
original conditional mean when both evaluated variables are pulled back. -/
theorem relayConditionalMean_pullback {Ω Ω' F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace F] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Ω') [IsProbabilityMeasure ν]
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {X : Ω' → F} (hX : Measurable X)
    {Z : Ω' → V n} (hZ : Measurable Z)
    (iZ : Integrable ((WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ Z) ν) :
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    μ[enc ∘ Z ∘ f | MeasurableSpace.comap (X ∘ f) inferInstance] =ᵐ[μ]
      ν[enc ∘ Z | MeasurableSpace.comap X inferInstance] ∘ f := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hν := condExp_ae_eq_integral_condDistrib hX hZ.aemeasurable hEnc iZ
  have hμ := condExp_ae_eq_integral_condDistrib (hX.comp hf.measurable)
    (hZ.comp hf.measurable).aemeasurable hEnc (hf.integrable_comp_of_integrable iZ)
  have hκ : condDistrib Z X ν = condDistrib (Z ∘ f) (X ∘ f) μ := by
    let K (P : {P : Measure Ω' // IsFiniteMeasure P}) : Kernel F (V n) :=
      letI := P.2
      condDistrib Z X P.1
    let P₀ : {P : Measure Ω' // IsFiniteMeasure P} := ⟨ν, inferInstance⟩
    let P₁ : {P : Measure Ω' // IsFiniteMeasure P} := ⟨μ.map f, inferInstance⟩
    have hSame : K P₀ = K P₁ := congrArg K (Subtype.ext hf.map_eq.symm)
    exact hSame.trans (condDistrib_pushforward_sample μ hf.measurable hX hZ)
  rw [← hκ] at hμ
  filter_upwards [hμ, hf.quasiMeasurePreserving.ae hν] with p hp h'f
  exact hp.trans h'f.symm

/-- A fresh centered Gaussian has zero conditional mean given the state in
its product joint law. -/
theorem relayEmulated_fresh_condMean_zero {Ω F : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace F] {n : ℕ} (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
    {X : Ω → F} (hX : Measurable X) {G : Ω → V n} (hG : Measurable G)
    (hLaw : μ.map G = gam n 1) (hFresh : μ.map (fun p => (X p, G p)) = (μ.map X).prod (gam n 1))
    (hCentered : (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(gam n 1)) = 0) :
    μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ G |
      MeasurableSpace.comap X inferInstance] =ᵐ[μ] 0 := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let 𝓖 := MeasurableSpace.comap G inferInstance
  let 𝓕 := MeasurableSpace.comap X inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hG' : StronglyMeasurable[𝓖] (enc ∘ G) :=
    (hEnc.comp (comap_measurable G : @Measurable Ω (V n) 𝓖 _ G)).stronglyMeasurable
  have hIndep : X ⟂ᵢ[μ] G :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hG.aemeasurable).2 (hLaw.symm ▸ hFresh)
  have hMean : (∫ p, enc (G p) ∂μ) = 0 := by
    rw [← integral_map hG.aemeasurable hEnc.aestronglyMeasurable, hLaw]
    exact hCentered
  have h := condExp_indep_eq (μ := μ) hG.comap_le hX.comap_le hG' hIndep.symm
  exact h.trans (Filter.EventuallyEq.of_eq (funext fun _ => hMean))

/-- The normalized KL of the signal law splits into the two finite costs
controlling the synthetic output and its posterior-mean correction. -/
theorem relayEmulated_finite_kl_split {F : Type*} [MeasurableSpace F] {n : ℕ}
    (P : Measure (F × V n)) [IsProbabilityMeasure P]
    (ρ : Measure F) [IsProbabilityMeasure ρ]
    {X m : F → V n} (hX : Measurable X) (hm : Measurable m) (S : ℝ)
    {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hFin : klDiv P (ρ ⊗ₘ gaussianProbeKernel m d) ≠ ⊤) :
    let q := d + w
    let θ (f : F) := m f - (d * Real.sqrt S) • X f
    let γ := gaussianProbeKernel (fun p : F × V n => p.2 + (w * Real.sqrt S) • X p.1) w
    let ν := gaussianProbeKernel (fun f => m f + (w * Real.sqrt S) • X f) q
    let χ := gaussianProbeKernel (fun p : F × V n =>
      (d / q) • p.2 + (w / q) • θ p.1) (d * w / q)
    let P' := (P ⊗ₘ γ).map (fun p => ((p.1.1, p.2), p.1.2))
    let D₁ := klDiv P'.fst (ρ ⊗ₘ ν)
    let D₂ := klDiv P' (P'.fst ⊗ₘ χ)
    D₁ ≠ ⊤ ∧ D₂ ≠ ⊤ ∧
      (klDiv P (ρ ⊗ₘ gaussianProbeKernel m d)).toReal / (n : ℝ) =
        D₁.toReal / (n : ℝ) + D₂.toReal / (n : ℝ) := by
  let q := d + w
  let θ (f : F) := m f - (d * Real.sqrt S) • X f
  let b₀ (p : F × V n) := p.2 + (w * Real.sqrt S) • X p.1
  let b₁ (f : F) := m f + (w * Real.sqrt S) • X f
  let z₁ (p : F × V n) := (d / q) • p.2 + (w / q) • θ p.1
  let γ := gaussianProbeKernel b₀ w
  let ν := gaussianProbeKernel b₁ q
  let χ := gaussianProbeKernel z₁ (d * w / q)
  let P' := (P ⊗ₘ γ).map (fun p => ((p.1.1, p.2), p.1.2))
  let R := ρ ⊗ₘ gaussianProbeKernel m d
  let D₁ := klDiv P'.fst (ρ ⊗ₘ ν)
  let D₂ := klDiv P' (P'.fst ⊗ₘ χ)
  have hq : 0 < q := add_pos hd hw
  have hb₀ : Measurable b₀ := measurable_snd.add
    ((measurable_const (a := w * Real.sqrt S)).smul (hX.comp measurable_fst))
  have hb₁ : Measurable b₁ := hm.add ((measurable_const (a := w * Real.sqrt S)).smul hX)
  have hθ : Measurable θ := hm.sub ((measurable_const (a := d * Real.sqrt S)).smul hX)
  have hz₁ : Measurable z₁ := ((measurable_const (a := d / q)).smul measurable_snd).add
    ((measurable_const (a := w / q)).smul (hθ.comp measurable_fst))
  haveI : IsMarkovKernel (gaussianProbeKernel m d) := gaussianProbeKernel_isMarkov hm hd
  haveI : IsMarkovKernel γ := gaussianProbeKernel_isMarkov hb₀ hw
  haveI : IsMarkovKernel ν := gaussianProbeKernel_isMarkov hb₁ hq
  haveI : IsMarkovKernel χ := gaussianProbeKernel_isMarkov hz₁ (by positivity)
  have hChain : klDiv P R = D₁ + D₂ := relayEmulated_kl_chain P R γ
    (ρ ⊗ₘ ν) χ (relayEmulated_reference_swap ρ hX hm S hd hw)
  have hAdd : D₁ + D₂ ≠ ⊤ := hChain ▸ hFin
  rw [ENNReal.add_ne_top] at hAdd
  obtain ⟨h₁, h₂⟩ := hAdd
  change D₁ ≠ ⊤ ∧ D₂ ≠ ⊤ ∧ (klDiv P R).toReal / (n : ℝ) = _
  exact ⟨h₁, h₂, by rw [hChain, ENNReal.toReal_add h₁ h₂, add_div]⟩

/-- The normalized squared-error norm satisfies the triangle inequality. -/
theorem sqrt_integral_nsq_sub_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} {A B : Ω → V n} (hA : Measurable A) (hB : Measurable B)
    (iA : Integrable (fun p => nsq (A p)) μ) (iB : Integrable (fun p => nsq (B p)) μ)
    {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (r * ∫ p, nsq (A p - B p) ∂μ) ≤
      Real.sqrt (r * ∫ p, nsq (A p) ∂μ) + Real.sqrt (r * ∫ p, nsq (B p) ∂μ) := by
  let a := ∫ p, nsq (A p) ∂μ
  let b := ∫ p, nsq (B p) ∂μ
  let d := ∫ p, dot (A p) (B p) ∂μ
  have ha : 0 ≤ a := integral_nonneg fun p => nsq_nonneg (A p)
  have hb : 0 ≤ b := integral_nonneg fun p => nsq_nonneg (B p)
  have iD := integrable_dot_of_square hA hB iA iB
  have hExpand : (∫ p, nsq (A p - B p) ∂μ) = a - 2 * d + b := by
    simp_rw [nsq_sub]
    have h : (∫ p, nsq (A p) - 2 * dot (A p) (B p) + nsq (B p) ∂μ) =
        (∫ p, nsq (A p) - 2 * dot (A p) (B p) ∂μ) + b :=
      integral_add (iA.sub (iD.const_mul 2)) iB
    have hg : (∫ p, nsq (A p) - 2 * dot (A p) (B p) ∂μ) =
        a - ∫ p, 2 * dot (A p) (B p) ∂μ := integral_sub iA (iD.const_mul 2)
    rw [h, hg, integral_const_mul]
  have hD : -d ≤ Real.sqrt a * Real.sqrt b :=
    (neg_le_abs d).trans (abs_integral_dot_le_sqrt_sqErrors hA hB iA iB)
  have hBound : a - 2 * d + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    nlinarith only [hD, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hExpand, Real.sqrt_mul hr, Real.sqrt_mul hr, Real.sqrt_mul hr, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hBound).trans_eq
      (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _)

/-- Conditional unbiasedness of the two errors is preserved by subtracting and
scaling them. Their two cost bounds give the emulation error of Lemma 7. -/
theorem relayEmulated_error_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    {A B : Ω → V n} (hA : Measurable A) (hB : Measurable B)
    (iA : Integrable (fun p => nsq (A p)) μ) (iB : Integrable (fun p => nsq (B p)) μ)
    {d w κ κ₁ κ₂ : ℝ} (hd : 0 ≤ d) (hw : 0 < w)
    (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂) (hκ : κ = κ₁ + κ₂)
    (hCostA : (1 / (n : ℝ)) * (∫ p, nsq (A p) ∂μ) ≤ 2 * (d + w) * κ₁)
    (hCostB : (1 / (n : ℝ)) * (∫ p, nsq (B p) ∂μ) ≤ 2 * d * (d + w) * κ₂ / w)
    {𝓕 : MeasurableSpace Ω}
    (hMeanA : μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ A | 𝓕] =ᵐ[μ] 0)
    (hMeanB : μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ B | 𝓕] =ᵐ[μ] 0) :
    let q := d + w
    let D (p : Ω) := (1 / Real.sqrt q) • (A p - B p)
    Integrable (fun p => nsq (D p)) μ ∧
      μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ D | 𝓕] =ᵐ[μ] 0 ∧
      Real.sqrt ((1 / (n : ℝ)) * ∫ p, nsq (D p) ∂μ) ≤ Real.sqrt (2 * (1 + d / w) * κ) := by
  letI : MeasurableSpace Ω := mΩ
  let q := d + w
  let r := 1 / (n : ℝ)
  let scale := 1 / Real.sqrt q
  let D (p : Ω) := scale • (A p - B p)
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  have hEnc : Measurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have iEnc {C : Ω → V n} (hC : Measurable C)
      (iC : Integrable (fun p => nsq (C p)) μ) : Integrable (enc ∘ C) μ := by
    have hLp : MemLp (enc ∘ C) 2 μ := by
      apply (memLp_two_iff_integrable_sq_norm (hEnc.comp hC).aestronglyMeasurable).2
      change Integrable (fun p => ‖enc (C p)‖ ^ 2) μ
      simp_rw [hNorm]
      exact iC
    exact hLp.integrable (by norm_num)
  have hAction : enc ∘ D = scale • ((enc ∘ A) - (enc ∘ B)) := rfl
  have hSq (p : Ω) : nsq (D p) = scale ^ 2 * nsq (A p - B p) := nsq_smul scale _
  have iD : Integrable (fun p => nsq (D p)) μ :=
    ((integrable_square_sub hA hB iA iB).const_mul (scale ^ 2)).congr
      (ae_of_all _ fun p => (hSq p).symm)
  refine ⟨iD, ?_, ?_⟩
  · change μ[enc ∘ D | 𝓕] =ᵐ[μ] 0
    rw [hAction]
    refine (condExp_smul (μ := μ) scale ((enc ∘ A) - (enc ∘ B)) 𝓕).trans ?_
    have hSub := condExp_sub (iEnc hA iA) (iEnc hB iB) 𝓕
    filter_upwards [hSub, hMeanA, hMeanB] with p hp ha hb
    change scale • (μ[(enc ∘ A) - (enc ∘ B) | 𝓕] p) = 0
    change (μ[(enc ∘ A) - (enc ∘ B) | 𝓕]) p =
      (μ[enc ∘ A | 𝓕] p) - (μ[enc ∘ B | 𝓕] p) at hp
    rw [hp, ha, hb]
    simp
  · let nA := Real.sqrt (r * ∫ p, nsq (A p) ∂μ)
    let nB := Real.sqrt (r * ∫ p, nsq (B p) ∂μ)
    let nD := Real.sqrt (r * ∫ p, nsq (D p) ∂μ)
    have hq : 0 < q := add_pos_of_nonneg_of_pos hd hw
    have hscale : 0 ≤ scale := by positivity
    have hScaling : nD = scale * Real.sqrt (r * ∫ p, nsq (A p - B p) ∂μ) := by
      dsimp only [nD, D]
      simp_rw [nsq_smul]
      rw [integral_const_mul, mul_left_comm, Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale]
    have hTriangle : nD ≤ (nA + nB) / Real.sqrt q := by
      rw [hScaling, div_eq_mul_inv, mul_comm (nA + nB)]
      have hScaleInv : scale = (Real.sqrt q)⁻¹ := one_div _
      rw [← hScaleInv]
      exact mul_le_mul_of_nonneg_left (sqrt_integral_nsq_sub_le hA hB iA iB (by positivity)) hscale
    exact (lemma_7_emul_error (n := n) (S12 := 0) (by norm_num) hd hw hκ₁ hκ₂ hκ
      (Real.sqrt_le_sqrt hCostA) (Real.sqrt_le_sqrt hCostB) hTriangle (0 : V n) 0).2

/-- The average Gaussian posterior KL controls the integrated squared
difference between the conditional mean and its Gaussian reference center. -/
theorem relayEmulated_conditional_mean_cost {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {a : F → V n} (ha : Measurable a) {v : ℝ} (hv : 0 < v)
    (hSq : ∀ᵐ f ∂ρ, Integrable (nsq : V n → ℝ) (κ f))
    (hFin : klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel a v) ≠ ⊤) :
    let m (f : F) :=
      WithLp.ofLp (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ f))
    Integrable (fun f => nsq (m f - a f)) ρ ∧
      (∫ f, nsq (m f - a f) ∂ρ) ≤ 2 * v *
        (klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel a v)).toReal := by
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let dec := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → V n)
  let ν := gaussianProbeKernel a v
  let m (f : F) := dec (∫ z, enc z ∂(κ f))
  let g (f : F) := nsq (m f - a f)
  let cost (f : F) := g f / (2 * v)
  haveI : IsMarkovKernel ν := gaussianProbeKernel_isMarkov ha hv
  have hEnc : StronglyMeasurable enc :=
    (show Continuous enc from by dsimp [enc]; fun_prop).stronglyMeasurable
  have hDec : Measurable dec := (show Continuous dec from by dsimp [dec]; fun_prop).measurable
  have hm : Measurable m := hDec.comp (hEnc.integral_kernel (κ := κ)).measurable
  have hg : Measurable g := measurable_nsq.comp (hm.sub ha)
  have hCost : Measurable cost := hg.div_const _
  obtain ⟨hFinFibre, hKLInt, hKL⟩ := klDiv_compProd_eq_integral_of_ne_top ρ κ ν hFin
  have hMean : ∀ᵐ f ∂ρ, cost f ≤ (klDiv (κ f) (ν f)).toReal := by
    filter_upwards [hSq, hFinFibre] with f hs hf
    have hMap : ν f = (gam n v).map (fun z => a f + z) := by
      rw [gaussianProbeKernel_map_gam ha hv, ← gam_map_sqrt_smul hv.le]
      have hA : Measurable (fun z : V n => a f + z) := measurable_const.add measurable_id
      have hS : Measurable (fun z : V n => Real.sqrt v • z) :=
        (measurable_const (a := Real.sqrt v)).smul measurable_id
      exact (Measure.map_map hA hS).symm
    have hFin' : klDiv (κ f) ((gam n v).map (fun z => a f + z)) ≠ ⊤ := by rwa [← hMap]
    exact hMap.symm ▸ gaussian_klDiv_ge_sq_mean (κ f) (a f) hv hs hFin'
  have iCost : Integrable cost ρ := hKLInt.mono' hCost.aestronglyMeasurable
    (hMean.mono fun f hf => by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (nsq_nonneg _) (by positivity))]
      exact hf)
  have iG : Integrable g ρ := (iCost.const_mul (2 * v)).congr
    (ae_of_all _ fun f => by
      change (2 * v) * (g f / (2 * v)) = g f
      exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hv.ne'))
  refine ⟨iG, ?_⟩
  have hBound := integral_mono_ae iCost hKLInt hMean
  change (∫ f, g f / (2 * v) ∂ρ) ≤ _ at hBound
  rw [integral_div, ← hKL] at hBound
  exact (div_le_iff₀ (mul_pos (by norm_num) hv)).mp hBound |>.trans_eq (mul_comm _ _)

/-- The posterior-mean divergence cost after scaling the synthetic shift
estimator by `q / w`. Normalizing the two integrals by the block length gives
the squared shift error in Lemma 7. -/
theorem relayEmulated_shift_posterior_cost {F : Type*} [MeasurableSpace F] {n : ℕ}
    (ρ : Measure (F × V n)) [IsProbabilityMeasure ρ]
    (κ : Kernel (F × V n) (V n)) [IsMarkovKernel κ] {θ : F → V n}
    (hθ : Measurable θ) {d w : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hSq : ∀ᵐ f ∂ρ, Integrable (nsq : V n → ℝ) (κ f))
    (hFin : let q := d + w
      let a (p : F × V n) := (d / q) • p.2 + (w / q) • θ p.1
      klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel a (d * w / q)) ≠ ⊤) :
    let q := d + w
    let a (p : F × V n) := (d / q) • p.2 + (w / q) • θ p.1
    let m (p : F × V n) := WithLp.ofLp
      (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ p))
    let Δ (p : F × V n) := (q / w) • (m p - (d / q) • p.2) - θ p.1
    Integrable (fun p => nsq (Δ p)) ρ ∧ (∫ p, nsq (Δ p) ∂ρ) ≤
      2 * d * q / w * (klDiv (ρ ⊗ₘ κ) (ρ ⊗ₘ gaussianProbeKernel a (d * w / q))).toReal := by
  let q := d + w
  let a (p : F × V n) := (d / q) • p.2 + (w / q) • θ p.1
  let m (p : F × V n) := WithLp.ofLp
    (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(κ p))
  let Δ (p : F × V n) := (q / w) • (m p - (d / q) • p.2) - θ p.1
  have hq : 0 < q := add_pos hd hw
  have ha : Measurable a := ((measurable_const (a := d / q)).smul measurable_snd).add
    ((measurable_const (a := w / q)).smul (hθ.comp measurable_fst))
  obtain ⟨hInt, hBound⟩ := relayEmulated_conditional_mean_cost ρ κ ha
    (div_pos (mul_pos hd hw) hq) hSq hFin
  have hScale : (q / w) * (w / q) = 1 := by field_simp [hq.ne', hw.ne']
  have hEq (p : F × V n) : Δ p = (q / w) • (m p - a p) := by
    change _ = (q / w) • (m p - ((d / q) • p.2 + (w / q) • θ p.1))
    rw [sub_add_eq_sub_sub, smul_sub, smul_smul, hScale, one_smul]
  have hSqEq (p : F × V n) : nsq (Δ p) = (q / w) ^ 2 * nsq (m p - a p) := by
    rw [hEq, nsq_smul]
  refine ⟨(hInt.const_mul ((q / w) ^ 2)).congr (ae_of_all _ fun p => (hSqEq p).symm), ?_⟩
  change (∫ p, nsq (Δ p) ∂ρ) ≤ _
  simp_rw [hSqEq]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hBound (sq_nonneg (q / w))).trans_eq ?_
  have hCoeff : (q / w) ^ 2 * (2 * (d * w / q)) = 2 * d * q / w := by
    field_simp [hq.ne', hw.ne']
  rw [← mul_assoc, hCoeff]

/-- A conditionally centered emulation error has zero correlation with
every square-integrable input vector measurable in the conditioning state. -/
theorem relayEmulated_orthogonal_input {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : MeasurableSpace Ω} {n : ℕ} {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ]
    (h𝓕 : 𝓕 ≤ mΩ) {X E : Ω → V n} (hE : @Measurable Ω (V n) mΩ _ E)
    (hX : @Measurable Ω (V n) 𝓕 _ X)
    (iE : Integrable (fun p => nsq (E p)) μ) (iX : Integrable (fun p => nsq (X p)) μ)
    (hZero : μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ E | 𝓕] =ᵐ[μ] 0) :
    (∫ p, dot (X p) (E p) ∂μ) = 0 := by
  letI : MeasurableSpace Ω := mΩ
  have hMean : (WithLp.toLp 2 ∘ (fun _ : Ω => (0 : V n)) : Ω → EuclideanSpace ℝ (Fin n))
      =ᵐ[μ] μ[WithLp.toLp 2 ∘ E | 𝓕] := hZero.symm
  have hCov := integral_dot_conditionalMean_eq h𝓕 hE hX iE iX hMean
  rw [integral_congr_ae (ae_of_all _ fun p => dot_comm (X p) (E p)), ← hCov]
  simp [dot]

set_option maxHeartbeats 700000 in
/-- The original synthetic observation and its conditional Gaussian transport
have the same conditional mean. The centered errors for the observation and
shift estimate give the final emulation error on the extension. -/
theorem relayEmulated_centered_extension_error {Ω F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace F] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (η : Kernel Ω (V n)) [IsMarkovKernel η]
    {ξ : Ω → F} (hξ : Measurable ξ) {B Θhat : Ω → V n} (hB : Measurable B) (hHat : Measurable Θhat)
    {b θ : F → V n} (hb : Measurable b) (hθ : Measurable θ)
    {v w κ κ₁ κ₂ : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (hκ : κ = κ₁ + κ₂)
    (hCentered : (∫ z, (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) ∂(gam n 1)) = 0)
    (hFresh : (μ ⊗ₘ η).map (fun p => (ξ p.1, p.2)) = (μ.map ξ).prod (gam n 1))
    (iB : Integrable ((WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ B) μ)
    (iHat : Integrable ((WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ Θhat) μ)
    (hMeanB : μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ B |
      MeasurableSpace.comap ξ inferInstance] =ᵐ[μ] WithLp.toLp 2 ∘ b ∘ ξ)
    (hMeanHat : μ[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ Θhat |
      MeasurableSpace.comap ξ inferInstance] =ᵐ[μ] WithLp.toLp 2 ∘ θ ∘ ξ)
    (iTransport : Integrable (fun p => nsq (B p.1 - (b (ξ p.1) + Real.sqrt (v + w) • p.2))) (μ ⊗ₘ η))
    (iShift : Integrable (fun p => nsq (Θhat p.1 - θ (ξ p.1))) (μ ⊗ₘ η))
    (hTransport : (1 / (n : ℝ)) *
      (∫ p, nsq (B p.1 - (b (ξ p.1) + Real.sqrt (v + w) • p.2)) ∂(μ ⊗ₘ η)) ≤ 2 * (v + w) * κ₁)
    (hShift : (1 / (n : ℝ)) * (∫ p, nsq (Θhat p.1 - θ (ξ p.1)) ∂(μ ⊗ₘ η)) ≤
      2 * v * (v + w) * κ₂ / w) :
    let Q := μ ⊗ₘ η
    let q := v + w
    let D (p : Ω × V n) := (1 / Real.sqrt q) •
      ((B p.1 - Θhat p.1) - (b (ξ p.1) + Real.sqrt q • p.2 - θ (ξ p.1)))
    let σ := MeasurableSpace.comap (ξ ∘ (Prod.fst : Ω × V n → Ω)) inferInstance
    Integrable (fun p => nsq (D p)) Q ∧
      Q[(WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n)) ∘ D | σ] =ᵐ[Q] 0 ∧
      Real.sqrt ((1 / (n : ℝ)) * ∫ p, nsq (D p) ∂Q) ≤ Real.sqrt (2 * (1 + v / w) * κ) := by
  let Ω' := Ω × V n
  let ambient : MeasurableSpace Ω' := Prod.instMeasurableSpace
  let Q := μ ⊗ₘ η
  let q := v + w
  let ξ' := ξ ∘ (Prod.fst : Ω' → Ω)
  let σ := MeasurableSpace.comap ξ' inferInstance
  letI : MeasurableSpace Ω' := ambient
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let S (p : Ω') := b (ξ' p) + Real.sqrt q • p.2
  let A (p : Ω') := B p.1 - S p
  let C (p : Ω') := Θhat p.1 - θ (ξ' p)
  have hξ' : Measurable ξ' := hξ.comp measurable_fst
  have hEnc : Measurable enc := (show Continuous enc from by dsimp [enc]; fun_prop).measurable
  have hProjection : MeasurePreserving (Prod.fst : Ω' → Ω) Q μ :=
    ⟨measurable_fst, Measure.fst_compProd μ η⟩
  have hState : Q.map ξ' = μ.map ξ := by
    change Q.map (ξ ∘ Prod.fst) = _
    rw [← Measure.map_map hξ measurable_fst, hProjection.map_eq]
  have hFresh' : Q.map (fun p => (ξ' p, p.2)) = (Q.map ξ').prod (gam n 1) := by
    rw [hState]
    exact hFresh
  have hGMap : Q.map (Prod.snd : Ω' → V n) = gam n 1 := by
    have h := congrArg (fun P : Measure (F × V n) => P.map Prod.snd) hFresh'
    rw [Measure.map_map measurable_snd (hξ'.prodMk measurable_snd)] at h
    haveI : IsProbabilityMeasure (Q.map ξ') :=
      (Measure.isProbabilityMeasure_map_iff hξ'.aemeasurable).2 inferInstance
    simpa only [Measure.map_snd_prod, measure_univ, one_smul, Function.comp_def] using h
  have hG : Q[enc ∘ Prod.snd | σ] =ᵐ[Q] 0 :=
    relayEmulated_fresh_condMean_zero Q hξ' measurable_snd hGMap hFresh' hCentered
  have hBLift : Q[enc ∘ B ∘ Prod.fst | σ] =ᵐ[Q] enc ∘ b ∘ ξ' :=
    (relayConditionalMean_pullback Q μ hProjection hξ hB iB).trans
      (hProjection.quasiMeasurePreserving.ae hMeanB)
  have hHatLift : Q[enc ∘ Θhat ∘ Prod.fst | σ] =ᵐ[Q] enc ∘ θ ∘ ξ' :=
    (relayConditionalMean_pullback Q μ hProjection hξ hHat iHat).trans
      (hProjection.quasiMeasurePreserving.ae hMeanHat)
  have ib : Integrable (enc ∘ b ∘ ξ') Q := integrable_condExp.congr hBLift
  have iθ : Integrable (enc ∘ θ ∘ ξ') Q := integrable_condExp.congr hHatLift
  have iG : Integrable (enc ∘ (Prod.snd : Ω' → V n)) Q := by
    have hLp : MemLp (enc ∘ (Prod.snd : Ω' → V n)) 2 Q := by
      apply (memLp_two_iff_integrable_sq_norm (hEnc.comp measurable_snd).aestronglyMeasurable).2
      have hNorm (z : V n) : ‖enc z‖ ^ 2 = nsq z := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
      change Integrable (fun p : Ω' => ‖enc p.2‖ ^ 2) Q
      simp_rw [hNorm]
      exact (integrable_map_measure measurable_nsq.aestronglyMeasurable
        measurable_snd.aemeasurable).1 (hGMap.symm ▸ integrable_nsq_gam_one)
    exact hLp.integrable (by norm_num)
  have hS : Measurable S := (hb.comp hξ').add ((measurable_const (a := Real.sqrt q)).smul measurable_snd)
  have hA : Measurable A := (hB.comp measurable_fst).sub hS
  have hC : Measurable C := (hHat.comp measurable_fst).sub (hθ.comp hξ')
  have hSEnc : enc ∘ S = (enc ∘ b ∘ ξ') + Real.sqrt q • (enc ∘ Prod.snd) := rfl
  have iS : Integrable (enc ∘ S) Q := hSEnc.symm ▸ ib.add (iG.smul (Real.sqrt q))
  have hCond {g : F → V n} (hg : Measurable g) (ig : Integrable (enc ∘ g ∘ ξ') Q) :
      Q[enc ∘ g ∘ ξ' | σ] = enc ∘ g ∘ ξ' := by
    have hSub : @Measurable Ω' (V n) σ _ (g ∘ ξ') :=
      hg.comp (comap_measurable ξ' : @Measurable Ω' F σ _ ξ')
    exact condExp_of_stronglyMeasurable hξ'.comap_le (hEnc.comp hSub).stronglyMeasurable ig
  have hSMean : Q[enc ∘ S | σ] =ᵐ[Q] enc ∘ b ∘ ξ' := by
    rw [hSEnc]
    refine (condExp_add ib (iG.smul (Real.sqrt q)) σ).trans ?_
    have hScale := (condExp_smul (μ := Q) (Real.sqrt q) (enc ∘ Prod.snd) σ).trans (hG.const_smul _)
    filter_upwards [hScale] with p hp
    change Q[enc ∘ b ∘ ξ' | σ] p + Q[Real.sqrt q • (enc ∘ Prod.snd) | σ] p = (enc ∘ b ∘ ξ') p
    rw [hCond hb ib, hp]
    simp
  have hMeanA : Q[enc ∘ A | σ] =ᵐ[Q] 0 := by
    have hEncA : enc ∘ A = (enc ∘ B ∘ Prod.fst) - (enc ∘ S) := rfl
    rw [hEncA]
    refine (condExp_sub (hProjection.integrable_comp_of_integrable iB) iS σ).trans ?_
    filter_upwards [hBLift, hSMean] with p hp hsp
    change Q[enc ∘ B ∘ Prod.fst | σ] p - Q[enc ∘ S | σ] p = 0
    rw [hp, hsp, sub_self]
  have hMeanC : Q[enc ∘ C | σ] =ᵐ[Q] 0 := by
    have hEncC : enc ∘ C = (enc ∘ Θhat ∘ Prod.fst) - (enc ∘ θ ∘ ξ') := rfl
    rw [hEncC]
    refine (condExp_sub (hProjection.integrable_comp_of_integrable iHat) iθ σ).trans ?_
    filter_upwards [hHatLift] with p hp
    change Q[enc ∘ Θhat ∘ Prod.fst | σ] p - Q[enc ∘ θ ∘ ξ' | σ] p = 0
    rw [hp, hCond hθ iθ, sub_self]
  have h := relayEmulated_error_bound hA hC iTransport iShift hv hw hκ₁ hκ₂ hκ
    hTransport hShift hMeanA hMeanC
  have hErr (p : Ω') : A p - C p =
      (B p.1 - Θhat p.1) - (S p - θ (ξ' p)) := by
    change (B p.1 - S p) - (Θhat p.1 - θ (ξ' p)) = _
    abel
  simpa only [hErr, S, ξ', σ, q, Function.comp_apply] using h

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
