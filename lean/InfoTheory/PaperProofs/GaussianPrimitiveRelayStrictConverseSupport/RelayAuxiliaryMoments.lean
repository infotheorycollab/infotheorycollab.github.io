import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayAuxiliaryGaussian
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayPriorLaw

/-! Second moments of the Gaussian residual used in the operational relay bound. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Two finite squared norms imply integrability of their inner product. -/
theorem integrable_dot_of_square {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {X Y : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun x => nsq (X x)) μ) (iY : Integrable (fun x => nsq (Y x)) μ) :
    Integrable (fun x => dot (X x) (Y x)) μ := by
  refine ((iX.add iY).div_const 2).mono'
    (measurable_dot.comp (hX.prodMk hY)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_dot_le _ _

/-- The sum of two vectors with finite second moments has finite second moment. -/
theorem integrable_square_add {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {X Y : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun x => nsq (X x)) μ) (iY : Integrable (fun x => nsq (Y x)) μ) :
    Integrable (fun x => nsq (X x + Y x)) μ := by
  simp_rw [nsq_add]
  exact (iX.add ((integrable_dot_of_square hX hY iX iY).const_mul 2)).add iY

private theorem integral_square_add {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} {X Y : Ω → V n} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun x => nsq (X x)) μ) (iY : Integrable (fun x => nsq (Y x)) μ) :
    (∫ x, nsq (X x + Y x) ∂μ) = (∫ x, nsq (X x) ∂μ) +
      2 * (∫ x, dot (X x) (Y x) ∂μ) + (∫ x, nsq (Y x) ∂μ) := by
  have iCross := (integrable_dot_of_square hX hY iX iY).const_mul 2
  have hPoint : (fun x => nsq (X x + Y x)) =
      ((fun x => nsq (X x)) + (fun x => 2 * dot (X x) (Y x))) + (fun x => nsq (Y x)) :=
    funext fun x => nsq_add (X x) (Y x)
  rw [hPoint, integral_add' (iX.add iCross) iY, integral_add' iX iCross, integral_const_mul]

/-- Independent standard Gaussian noise has zero covariance with any vector of
finite second moment. -/
theorem integral_dot_eq_zero_of_gaussian_product {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X G : Ω → V n}
    (hX : Measurable X) (hG : Measurable G) (iX : Integrable (fun x => nsq (X x)) μ)
    (hJoint : μ.map (fun x => (X x, G x)) = (μ.map X).prod (gam n 1)) :
    ∫ x, dot (X x) (G x) ∂μ = 0 := by
  let _ : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have iFst : Integrable (fun x : V n × V n => nsq x.1) ((μ.map X).prod (gam n 1)) :=
    ((integrable_map_measure measurable_nsq.aestronglyMeasurable hX.aemeasurable).2 iX).comp_fst _
  have iSnd : Integrable (fun x : V n × V n => nsq x.2) ((μ.map X).prod (gam n 1)) :=
    integrable_nsq_gam_one.comp_snd _
  rw [← integral_map (hX.prodMk hG).aemeasurable measurable_dot.aestronglyMeasurable,
    hJoint, integral_prod _ (integrable_dot_of_square measurable_fst measurable_snd iFst iSnd)]
  simp only [integral_dot_const_gam_one, integral_zero]

/-- A Gaussian residual with centered codeword/noise cross terms has an exact second
moment determined by the codeword power and the correlation of the two old noises. -/
theorem gaussian_residual_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {X N G : Ω → V n}
    (hX : Measurable X) (hN : Measurable N) (hG : Measurable G)
    (iX : Integrable (fun p => nsq (X p)) μ)
    (hXN : μ.map (fun p => (X p, N p)) = (μ.map X).prod (gam n 1))
    (hXG : μ.map (fun p => (X p, G p)) = (μ.map X).prod (gam n 1))
    (s α a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    let R := fun p : Ω × V n => s • X p.1 + ((-α) • N p.1 + a • G p.1) + b • p.2
    Integrable (fun p => nsq (R p)) (μ.prod (gam n 1)) ∧
      (∫ p, nsq (R p) ∂(μ.prod (gam n 1))) =
        s ^ 2 * (∫ p, nsq (X p) ∂μ) + (1 + α ^ 2) * n -
          2 * α * a * (∫ p, dot (N p) (G p) ∂μ) := by
  let U (p : Ω) := s • X p
  let L (p : Ω) := (-α) • N p
  let H (p : Ω) := a • G p
  let T (p : Ω) := U p + (L p + H p)
  let γ := gam n 1
  let ζ := μ.prod γ
  let U0 (p : Ω × V n) := T p.1
  let B (p : Ω × V n) := b • p.2
  have hNm : μ.map N = γ := by
    rw [← Measure.snd_map_prodMk hX hN, hXN]
    simp [γ]
  have hGm : μ.map G = γ := by
    rw [← Measure.snd_map_prodMk hX hG, hXG]
    simp [γ]
  have iN : Integrable (fun p => nsq (N p)) μ := by
    change Integrable (nsq ∘ N) μ
    rw [← integrable_map_measure measurable_nsq.aestronglyMeasurable hN.aemeasurable, hNm]
    exact integrable_nsq_gam_one
  have iG : Integrable (fun p => nsq (G p)) μ := by
    change Integrable (nsq ∘ G) μ
    rw [← integrable_map_measure measurable_nsq.aestronglyMeasurable hG.aemeasurable, hGm]
    exact integrable_nsq_gam_one
  have hU : Measurable U := (measurable_const (a := s)).smul hX
  have hL : Measurable L := (measurable_const (a := -α)).smul hN
  have hH : Measurable H := (measurable_const (a := a)).smul hG
  have hT : Measurable T := hU.add (hL.add hH)
  have hU0 : Measurable U0 := hT.comp measurable_fst
  have hB : Measurable B := (measurable_const (a := b)).smul measurable_snd
  have iU : Integrable (fun p => nsq (U p)) μ := by simpa only [U, nsq_smul] using iX.const_mul (s ^ 2)
  have iL : Integrable (fun p => nsq (L p)) μ := by simpa only [L, nsq_smul] using iN.const_mul ((-α) ^ 2)
  have iH : Integrable (fun p => nsq (H p)) μ := by simpa only [H, nsq_smul] using iG.const_mul (a ^ 2)
  have iT : Integrable (fun p => nsq (T p)) μ :=
    integrable_square_add hU (hL.add hH) iU (integrable_square_add hL hH iL iH)
  have iU0 : Integrable (fun p => nsq (U0 p)) ζ := iT.comp_fst γ
  have iFresh : Integrable (fun p : Ω × V n => nsq p.2) ζ := integrable_nsq_gam_one.comp_snd μ
  have iB : Integrable (fun p => nsq (B p)) ζ := by simpa only [B, nsq_smul] using iFresh.const_mul (b ^ 2)
  have eXN := integral_dot_eq_zero_of_gaussian_product hX hN iX hXN
  have eXG := integral_dot_eq_zero_of_gaussian_product hX hG iX hXG
  have eUL : ∫ p, dot (U p) (L p) ∂μ = 0 := by
    simp_rw [U, L, dot_smul_left, dot_smul_right, integral_const_mul, eXN, mul_zero]
  have eUH : ∫ p, dot (U p) (H p) ∂μ = 0 := by
    simp_rw [U, H, dot_smul_left, dot_smul_right, integral_const_mul, eXG, mul_zero]
  have eULH : ∫ p, dot (U p) (L p + H p) ∂μ = 0 := by
    simp_rw [dot_add_right]
    rw [integral_add (integrable_dot_of_square hU hL iU iL) (integrable_dot_of_square hU hH iU iH),
      eUL, eUH, add_zero]
  have eN : ∫ p, nsq (N p) ∂μ = (n : ℝ) := by
    rw [← integral_map hN.aemeasurable measurable_nsq.aestronglyMeasurable, hNm]
    exact integral_nsq_gam_one
  have eG : ∫ p, nsq (G p) ∂μ = (n : ℝ) := by
    rw [← integral_map hG.aemeasurable measurable_nsq.aestronglyMeasurable, hGm]
    exact integral_nsq_gam_one
  have eT : (∫ p, nsq (T p) ∂μ) =
      s ^ 2 * (∫ p, nsq (X p) ∂μ) + (α ^ 2 + a ^ 2) * n -
        2 * α * a * (∫ p, dot (N p) (G p) ∂μ) := by
    change (∫ p, nsq (U p + (L p + H p)) ∂μ) = _
    rw [integral_square_add (X := U) (Y := fun p => L p + H p) hU (hL.add hH) iU
      (integrable_square_add hL hH iL iH), eULH,
      integral_square_add hL hH iL iH]
    simp_rw [U, L, H, nsq_smul, dot_smul_left, dot_smul_right, integral_const_mul, eN, eG]
    ring
  have eU0 : (∫ p, nsq (U0 p) ∂ζ) = ∫ p, nsq (T p) ∂μ := by
    rw [integral_prod _ iU0]
    simp [U0, γ]
  have eB : (∫ p, nsq (B p) ∂ζ) = b ^ 2 * n := by
    rw [integral_prod _ iB]
    simp [B, γ, nsq_smul, integral_const_mul, integral_nsq_gam_one]
  have eU0B : ∫ p, dot (U0 p) (B p) ∂ζ = 0 := by
    rw [integral_prod _ (integrable_dot_of_square hU0 hB iU0 iB)]
    simp [U0, B, γ, dot_smul_right, integral_const_mul, integral_dot_const_gam_one]
  refine ⟨integrable_square_add hU0 hB iU0 iB, ?_⟩
  change (∫ p, nsq (U0 p + B p) ∂ζ) = _
  rw [integral_square_add hU0 hB iU0 iB, eU0, eU0B, eB, eT]
  linear_combination (n : ℝ) * hab

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- On the coupling extension, the Gaussian correlation bound and auxiliary residual
power estimate hold under any finite input prior. -/
theorem relayAuxiliaryResidual_moments_prior [NeZero M] [NeZero K]
    (π : Measure (Fin M)) [IsProbabilityMeasure π] (hn : 0 < n)
    (S12 S13 α a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((priorLaw n π).map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let ζ := ν.prod (gam n 1)
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    let R := fun p : (((Fin M × Fin K) × V n) × V n) × V n => D p - α • p.1.1.2
    (1 / (n : ℝ)) * (∫ p, dot p.1.2 p.2 ∂ν) ≤ 1 ∧
    Integrable (fun p => nsq (R p)) ζ ∧
      (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂ζ) ≤
        (Real.sqrt S13 - α * Real.sqrt S12) ^ 2 + 1 + α ^ 2 -
          2 * α * a * ((1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂ν) := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S12 p))
  let κ := c.relaySliceKernel S12
  let ν := (ρ ⊗ₘ κ) ⊗ₘ η
  let ζ := ν.prod (gam n 1)
  let Ω := ((Fin M × Fin K) × V n) × V n
  let Q (p : Fin M × V n × V n) := ((p.1, c.J S12 p), c.Z S12 p)
  let X (p : Ω) := c.x p.1.1.1
  let N (p : Ω) := p.1.2 - Real.sqrt S12 • X p
  let U (p : (Fin M × Fin K) × V n) := (c.x p.1.1, p.2 - Real.sqrt S12 • c.x p.1.1)
  let T (p : Ω) := (p.1.1, p.2)
  let L (p : (Fin M × Fin K) × V n) := (c.x p.1.1, p.2)
  let s := Real.sqrt S13 - α * Real.sqrt S12
  let R (p : Ω × V n) := Real.sqrt S13 • X p.1 + (a • p.1.2 + b • p.2) - α • p.1.1.2
  have hX : Measurable X :=
    (measurable_of_finite c.x).comp (measurable_fst.comp (measurable_fst.comp measurable_fst))
  have hN : Measurable N := (measurable_snd.comp measurable_fst).sub ((measurable_const (a := Real.sqrt S12)).smul hX)
  have hQ : Measurable Q := (measurable_fst.prodMk (c.measurable_J S12)).prodMk (c.measurable_Z S12)
  have hCodeword : Measurable (fun p : (Fin M × Fin K) × V n => c.x p.1.1) :=
    (measurable_of_finite c.x).comp (measurable_fst.comp measurable_fst)
  have hU : Measurable U :=
    hCodeword.prodMk (measurable_snd.sub ((measurable_const (a := Real.sqrt S12)).smul hCodeword))
  have hL : Measurable L := hCodeword.prodMk measurable_snd
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hSource : ν.map Prod.fst = μ.map Q := by
    rw [show ν.map Prod.fst = ρ ⊗ₘ κ from Measure.fst_compProd _ _]
    exact (c.relaySlice_jointLaw_prior S12 π).symm
  have hNoise : (fun p : Ω => (X p, N p)) = U ∘ Prod.fst := rfl
  have hCodeNoise : U ∘ Q = Prod.map c.x (Prod.fst : V n × V n → V n) := by
    funext p
    simp [U, Q, RelayCode.Z, Prod.map]
  have hNJoint : ν.map (fun p => (X p, N p)) = (π.map c.x).prod (gam n 1) := by
    rw [hNoise, ← Measure.map_map hU measurable_fst, hSource, Measure.map_map hU hQ,
      hCodeNoise, show μ = π.prod ((gam n 1).prod (gam n 1)) from rfl,
      ← Measure.map_prod_map _ _ (measurable_of_finite c.x) measurable_fst, Measure.map_fst_prod]
    simp
  have hXm : ν.map X = π.map c.x := by
    rw [← Measure.fst_map_prodMk hX hN, hNJoint]
    simp
  have hXN : ν.map (fun p => (X p, N p)) = (ν.map X).prod (gam n 1) := hNJoint.trans (by rw [hXm])
  have hState : ν.map T = ρ.prod (gam n 1) := coupling_stateNoise_jointLaw ρ κ η hLaw
  have hXG : ν.map (fun p => (X p, p.2)) = (ν.map X).prod (gam n 1) := by
    change ν.map (L ∘ T) = _
    rw [← Measure.map_map hL hT, hState]
    change (ρ.prod (gam n 1)).map (Prod.map (c.x ∘ Prod.fst) id) = _
    rw [← Measure.map_prod_map _ _ ((measurable_of_finite c.x).comp measurable_fst) measurable_id,
      Measure.map_id]
    congr 1
    rw [← Measure.fst_map_prodMk hX measurable_snd]
    change ρ.map (c.x ∘ Prod.fst) = (ν.map (L ∘ T)).fst
    rw [← Measure.map_map hL hT, hState]
    change _ = ((ρ.prod (gam n 1)).map (Prod.map (c.x ∘ Prod.fst) id)).fst
    rw [← Measure.map_prod_map _ _ ((measurable_of_finite c.x).comp measurable_fst) measurable_id,
      Measure.map_id]
    simp
  have iX : Integrable (fun p => nsq (X p)) ν :=
    (integrable_const (n : ℝ)).mono' (measurable_nsq.comp hX).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]; exact c.hpow _)
  have eX : (∫ p, nsq (X p) ∂ν) ≤ (n : ℝ) := by
    simpa using (integral_mono iX (integrable_const (n : ℝ)) fun p => c.hpow p.1.1.1)
  obtain ⟨hIntegrable, hMoment⟩ :=
    gaussian_residual_second_moment hX hN measurable_snd iX hXN hXG s α a b hab
  have hR (p : Ω × V n) : s • X p.1 + ((-α) • N p.1 + a • p.1.2) + b • p.2 = R p := by
    ext i
    simp [s, N, R]
    ring
  simp_rw [hR] at hIntegrable hMoment
  have hG : Measurable (Prod.snd : Ω → V n) := measurable_snd
  have hCross := integral_dot_eq_zero_of_gaussian_product hX hG iX hXG
  have iG : Integrable (fun p : Ω => nsq p.2) ν := by
    change Integrable (nsq ∘ Prod.snd) ν
    rw [← integrable_map_measure measurable_nsq.aestronglyMeasurable hG.aemeasurable,
      ← Measure.snd_map_prodMk hX hG, hXG]
    simpa using (integrable_nsq_gam_one : Integrable (nsq : V n → ℝ) (gam n 1))
  have iN : Integrable (fun p => nsq (N p)) ν := by
    change Integrable (nsq ∘ N) ν
    rw [← integrable_map_measure measurable_nsq.aestronglyMeasurable hN.aemeasurable,
      ← Measure.snd_map_prodMk hX hN, hXN]
    simpa using (integrable_nsq_gam_one : Integrable (nsq : V n → ℝ) (gam n 1))
  have hZ (p : Ω) : p.1.2 = N p + Real.sqrt S12 • X p := by simp [N]
  have hCorr : (∫ p, dot p.1.2 p.2 ∂ν) = ∫ p, dot (N p) p.2 ∂ν := by
    have hDot (p : Ω) : dot p.1.2 p.2 = dot (N p) p.2 + Real.sqrt S12 * dot (X p) p.2 := by
      rw [hZ p, dot_add_left, dot_smul_left]
    simp_rw [hDot]
    rw [integral_add (integrable_dot_of_square hN hG iN iG)
      ((integrable_dot_of_square hX hG iX iG).const_mul _), integral_const_mul, hCross, mul_zero, add_zero]
  have eN : (∫ p, nsq (N p) ∂ν) = (n : ℝ) := by
    rw [← integral_map hN.aemeasurable measurable_nsq.aestronglyMeasurable,
      ← Measure.snd_map_prodMk hX hN, hXN]
    simp [integral_nsq_gam_one]
  have eG : (∫ p : Ω, nsq p.2 ∂ν) = (n : ℝ) := by
    rw [← integral_map hG.aemeasurable measurable_nsq.aestronglyMeasurable,
      ← Measure.snd_map_prodMk hX hG, hXG]
    simp [integral_nsq_gam_one]
  have hDot : (∫ p, dot (N p) p.2 ∂ν) ≤ (n : ℝ) := by
    have hBound := integral_mono (integrable_dot_of_square hN hG iN iG) ((iN.add iG).div_const 2)
      (fun p => (le_abs_self _).trans (abs_dot_le (N p) p.2))
    rw [integral_div, integral_add' iN iG, eN, eG] at hBound
    linarith
  have hCorrBound : (1 / (n : ℝ)) * (∫ p, dot p.1.2 p.2 ∂ν) ≤ 1 := by
    rw [hCorr]
    exact (mul_le_mul_of_nonneg_left hDot (by positivity)).trans_eq (by
      field_simp [Nat.cast_ne_zero.mpr hn.ne'])
  refine ⟨hCorrBound, hIntegrable, ?_⟩
  change (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂ζ) ≤ _
  rw [hMoment, hCorr]
  have hScale := mul_le_mul_of_nonneg_left eX (sq_nonneg s)
  calc
    _ ≤ (1 / (n : ℝ)) * (s ^ 2 * n + (1 + α ^ 2) * n -
        2 * α * a * (∫ p, dot (N p) p.2 ∂ν)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hScale]
    _ = _ := by
      dsimp only [s]
      field_simp [Nat.cast_ne_zero.mpr hn.ne']
      ring

/-- On the coupling extension, the auxiliary destination residual has the moment
bound used in Lemma 3 for every admissible Gaussian draw. -/
theorem relayAuxiliaryResidual_second_moment [NeZero M] [NeZero K] (hn : 0 < n)
    (S12 S13 α a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (η : Kernel ((Fin M × Fin K) × V n) (V n)) [IsMarkovKernel η]
    (hLaw : ∀ᵐ f ∂((codeLaw n M).map (fun p => (p.1, c.J S12 p))),
      (c.relaySliceKernel S12 f).bind (fun v => η (f, v)) = gam n 1) :
    let ρ := (codeLaw n M).map (fun p => (p.1, c.J S12 p))
    let ν := (ρ ⊗ₘ c.relaySliceKernel S12) ⊗ₘ η
    let ζ := ν.prod (gam n 1)
    let D := fun p : (((Fin M × Fin K) × V n) × V n) × V n =>
      Real.sqrt S13 • c.x p.1.1.1.1 + (a • p.1.2 + b • p.2)
    let R := fun p : (((Fin M × Fin K) × V n) × V n) × V n => D p - α • p.1.1.2
    Integrable (fun p => nsq (R p)) ζ ∧
      (1 / (n : ℝ)) * (∫ p, nsq (R p) ∂ζ) ≤
        (Real.sqrt S13 - α * Real.sqrt S12) ^ 2 + 1 + α ^ 2 -
          2 * α * a * ((1 / (n : ℝ)) * ∫ p, dot p.1.2 p.2 ∂ν) :=
  (c.relayAuxiliaryResidual_moments_prior (unif (Fin M)) hn S12 S13 α a b hab η hLaw).2

end RelayCode

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
