import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TransportHelpers
import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.TransportAsymp

/-!
# Lemma 3: One-Arrow Perturbed Entropy-Deficit Bound

Proves genuinely from `ShannonEPI`, `GaussianT2`, `KantorovichDuality`, `TransportHelpers`, and
`TransportAsymp`:
- `lemma_3_step2_W2`: Step 2 — conditional Gaussian Talagrand `T₂` + Kantorovich duality
  giving `W₂²(T₂, T₂*) ≤ 2 s₂ (D(T₂ ‖ G_B) - D(L₂ ‖ G_{B - s₂}))`.
- `lemma_3_deficit`: **Lemma 3 (`lem:deficit`, eq. (15))** — full assembly via Step 3
  distributional identification + Shannon EPI + Jensen + exact `Δ₁, Δ₂` cancellation,
  Step 4 Gaussian smoothing (`klDiv_gaussian_smoothing_le`), and power-deficit inequalities.
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

variable {n : ℕ}

/-! ### Reusable local helpers for `compProd`, `convM`, `scaleM` -/

private lemma map_fst_compProd_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    (μ ⊗ₘ κ).map Prod.fst = μ := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (measurable_fst hs)]
  have hpt : ∀ a : α, κ a (Prod.mk a ⁻¹' (Prod.fst ⁻¹' s)) = s.indicator (fun _ => (1 : ℝ≥0∞)) a := by
    intro a; by_cases ha : a ∈ s
    · have hpre : (Prod.mk a ⁻¹' (Prod.fst ⁻¹' s) : Set β) = Set.univ := by ext b; simp [ha]
      rw [hpre, measure_univ, Set.indicator_of_mem ha]
    · have hpre : (Prod.mk a ⁻¹' (Prod.fst ⁻¹' s) : Set β) = ∅ := by ext b; simp [ha]
      rw [hpre, measure_empty, Set.indicator_of_notMem ha]
  simp_rw [hpt]
  exact lintegral_indicator_one hs

private lemma isProb_convM (ν₁ ν₂ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsProbabilityMeasure (convM ν₁ ν₂) := by
  unfold convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  exact ⟨by rw [Measure.map_apply hadd MeasurableSet.univ]; simp⟩

private lemma scaleM_gam (c : ℝ) {w : ℝ} (hw : 0 < w) :
    scaleM c (gam n w) = gam n (c ^ 2 * w) := by
  unfold scaleM gam
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hsc : Measurable (fun z : V n => c • z) := by fun_prop
  rw [Measure.map_apply hsc (MeasurableSet.univ_pi hs)]
  have hpre : (fun z : V n => c • z) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (fun t : ℝ => c * t) ⁻¹' s i := by ext z; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1d : (gaussianReal 0 w.toNNReal).map (fun t => c * t) =
      gaussianReal 0 (c ^ 2 * w).toNNReal := by
    have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := w.toNNReal) c
    rw [h]; congr 1
    · simp
    · ext; simp [Real.coe_toNNReal w hw.le, Real.coe_toNNReal (c ^ 2 * w) (mul_nonneg (sq_nonneg c) hw.le)]
  have hmul : Measurable (fun t : ℝ => c * t) := by fun_prop
  rw [← h1d, Measure.map_apply hmul (hs i)]

private lemma convM_comm (ν₁ ν₂ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    convM ν₁ ν₂ = convM ν₂ ν₁ := by
  unfold convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [← Measure.prod_swap (μ := ν₂) (ν := ν₁), Measure.map_map hadd measurable_swap]
  congr 1; funext p; exact add_comm p.2 p.1

private lemma convM_assoc (ν₁ ν₂ ν₃ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    convM (convM ν₁ ν₂) ν₃ = convM ν₁ (convM ν₂ ν₃) := by
  unfold convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hadd hs, Measure.map_apply hadd hs,
    ← lintegral_indicator_one (hadd hs), ← lintegral_indicator_one (hadd hs)]
  have hm_ind : Measurable (((fun p : V n × V n => p.1 + p.2) ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞)) :=
    measurable_const.indicator (hadd hs)
  rw [lintegral_prod _ hm_ind.aemeasurable, lintegral_prod _ hm_ind.aemeasurable]
  have hL : ∀ x : V n, ∫⁻ z : V n, ((fun p : V n × V n => p.1 + p.2) ⁻¹' s).indicator
      (1 : V n × V n → ℝ≥0∞) (x, z) ∂ν₃ =
      ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (x + z) ∂ν₃ := fun _ => rfl
  simp_rw [hL]
  have hm_outer : Measurable (fun x : V n => ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (x + z) ∂ν₃) :=
    ((measurable_const.indicator hs).comp hadd).lintegral_prod_right'
  have hm_oa : Measurable (fun a : V n × V n => ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (a.1 + a.2 + z) ∂ν₃) :=
    hm_outer.comp hadd
  rw [lintegral_map hm_outer hadd, lintegral_prod _ hm_oa.aemeasurable]
  refine lintegral_congr fun x₁ => ?_
  have hm_in : Measurable (fun y : V n => s.indicator (1 : V n → ℝ≥0∞) (x₁ + y)) :=
    (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
  have hm_ia : Measurable (fun p : V n × V n => s.indicator (1 : V n → ℝ≥0∞) (x₁ + (p.1 + p.2))) :=
    hm_in.comp hadd
  have hR : ∫⁻ y : V n, ((fun p : V n × V n => p.1 + p.2) ⁻¹' s).indicator
      (1 : V n × V n → ℝ≥0∞) (x₁, y) ∂Measure.map (fun p => p.1 + p.2) (ν₂.prod ν₃) =
      ∫⁻ y : V n, s.indicator (1 : V n → ℝ≥0∞) (x₁ + y) ∂Measure.map (fun p => p.1 + p.2) (ν₂.prod ν₃) := rfl
  rw [hR, lintegral_map hm_in hadd, lintegral_prod _ hm_ia.aemeasurable]
  refine lintegral_congr fun x₂ => lintegral_congr fun x₃ => ?_
  have : x₁ + x₂ + x₃ = x₁ + (x₂ + x₃) := by abel
  by_cases h : x₁ + (x₂ + x₃) ∈ s <;> simp [Set.indicator, this, h]

private lemma convM_dirac_zero (ν : Measure (V n)) [IsProbabilityMeasure ν] :
    convM ν (Measure.dirac 0) = ν := by
  unfold convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  refine Measure.ext fun s hs => ?_
  have hm_ind : Measurable (((fun p : V n × V n => p.1 + p.2) ⁻¹' s).indicator (1 : V n × V n → ℝ≥0∞)) :=
    measurable_const.indicator (hadd hs)
  rw [Measure.map_apply hadd hs, ← lintegral_indicator_one (hadd hs),
    lintegral_prod _ hm_ind.aemeasurable]
  simp_rw [lintegral_dirac]
  have hpt : (fun x : V n => ((fun p : V n × V n => p.1 + p.2) ⁻¹' s).indicator
      (1 : V n × V n → ℝ≥0∞) (x, 0)) = s.indicator (1 : V n → ℝ≥0∞) := by
    funext x; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  rw [hpt, lintegral_indicator_one hs]

private lemma dirac_zero_convM (ν : Measure (V n)) [IsProbabilityMeasure ν] :
    convM (Measure.dirac 0) ν = ν := by
  rw [convM_comm, convM_dirac_zero]

private lemma hasFinSecMom_convM (ν₁ ν₂ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hm₁ : HasFinSecMom ν₁) (hm₂ : HasFinSecMom ν₂) :
    HasFinSecMom (convM ν₁ ν₂) := by
  unfold HasFinSecMom convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [integrable_map_measure measurable_nsq.aestronglyMeasurable hadd.aemeasurable]
  have h1 := (hm₁.const_mul 2).comp_fst ν₂
  have h2 := (hm₂.const_mul 2).comp_snd ν₁
  refine (h1.add h2).mono' (measurable_nsq.comp hadd).aestronglyMeasurable (ae_of_all _ fun p => ?_)
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _), Pi.add_apply]
  exact nsq_add_le p.1 p.2

private lemma scaleM_convM (c : ℝ) (ν₁ ν₂ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    scaleM c (convM ν₁ ν₂) = convM (scaleM c ν₁) (scaleM c ν₂) := by
  unfold scaleM convM
  have hsc : Measurable (fun x : V n => c • x) := by fun_prop
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [Measure.map_map hsc hadd, Measure.map_prod_map ν₁ ν₂ hsc hsc,
    Measure.map_map hadd (hsc.prodMap hsc)]
  congr 1; funext p; simp [smul_add]

private lemma secMom_convM_zero_mean (ν₁ ν₂ : Measure (V n))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hm₁ : HasFinSecMom ν₁) (hm₂ : HasFinSecMom ν₂)
    (hc₂ : meanVec ν₂ = 0) :
    secMom (convM ν₁ ν₂) = secMom ν₁ + secMom ν₂ := by
  unfold secMom convM
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [integral_map hadd.aemeasurable measurable_nsq.aestronglyMeasurable]
  have hrew : (fun p : V n × V n => nsq (p.1 + p.2)) =
      fun p => nsq p.1 + 2 * dot p.1 p.2 + nsq p.2 := funext fun p => nsq_add p.1 p.2
  rw [hrew]
  have h1 : Integrable (fun p : V n × V n => nsq p.1) (ν₁.prod ν₂) := hm₁.comp_fst ν₂
  have h2 : Integrable (fun p : V n × V n => nsq p.2) (ν₁.prod ν₂) := hm₂.comp_snd ν₁
  have hdot_m : Measurable (fun p : V n × V n => 2 * dot p.1 p.2) := by
    unfold dot; fun_prop
  have hdot : Integrable (fun p : V n × V n => 2 * dot p.1 p.2) (ν₁.prod ν₂) := by
    refine (h1.add h2).mono' hdot_m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]; simp only [Pi.add_apply]
    linarith [abs_dot_le p.1 p.2]
  have h1d : Integrable (fun p : V n × V n => nsq p.1 + 2 * dot p.1 p.2) (ν₁.prod ν₂) :=
    h1.add hdot
  rw [integral_add h1d h2, integral_add h1 hdot]
  have hi1 : ∫ p : V n × V n, nsq p.1 ∂(ν₁.prod ν₂) = ∫ x, nsq x ∂ν₁ := by
    rw [integral_prod _ h1]; simp
  have hi2 : ∫ p : V n × V n, nsq p.2 ∂(ν₁.prod ν₂) = ∫ y, nsq y ∂ν₂ := by
    rw [integral_prod _ h2]; simp
  have hidot : ∫ p : V n × V n, 2 * dot p.1 p.2 ∂(ν₁.prod ν₂) = 0 := by
    rw [integral_prod _ hdot]
    have hinner : ∀ x : V n, ∫ y : V n, 2 * dot x y ∂ν₂ = 0 := fun x => by
      rw [integral_const_mul]; unfold dot
      rw [integral_finsetSum _ fun i _ =>
        (integrable_coord_of_hasFinSecMom hm₂ i).const_mul (x i)]
      have h0 : ∀ i : Fin n, ∫ y : V n, x i * y i ∂ν₂ = 0 := fun i => by
        rw [integral_const_mul]; have hm0 : ∫ y : V n, y i ∂ν₂ = 0 := congrFun hc₂ i
        rw [hm0, mul_zero]
      simp [h0]
    simp [hinner]
  rw [hi1, hi2, hidot, add_zero]

private lemma meanVec_scaleM (c : ℝ) (ν : Measure (V n)) [IsProbabilityMeasure ν]
    (hc : meanVec ν = 0) : meanVec (scaleM c ν) = 0 := by
  ext i
  unfold meanVec scaleM
  have hsc : Measurable (fun x : V n => c • x) := by fun_prop
  rw [integral_map hsc.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, Pi.zero_apply]
  have hm0 : ∫ y : V n, y i ∂ν = 0 := congrFun hc i
  rw [hm0, mul_zero]

/-! ### Helper: `klDiv` of `L₂ ⊗ₘ κ₁` vs `L₂ ⊗ₘ κ₂` as integral of fiberwise `klDiv` -/

/-- Fiberwise KL disintegration: for probability measure `μ` and Markov kernels `κ, η`,
if `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ⊤`, then for `μ`-a.e. `x`, `klDiv (κ x) (η x) ≠ ⊤` and
`∫ x, (klDiv (κ x) (η x)).toReal ∂μ = (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal`. -/
lemma integral_toReal_klDiv_fiber {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hfin : klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≠ ⊤) :
    (∀ᵐ x ∂μ, klDiv (κ x) (η x) ≠ ⊤) ∧
      Integrable (fun x => (klDiv (κ x) (η x)).toReal) μ ∧
      ∫ x, (klDiv (κ x) (η x)).toReal ∂μ = (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal := by
  have ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hfin
  have hac_ae : ∀ᵐ x ∂μ, κ x ≪ η x := Measure.absolutelyContinuous_compProd_right_iff.mp hac
  have hrn : ∀ᵐ x ∂μ, ∀ᵐ y ∂(κ x), (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) (x, y) = (κ x).rnDeriv (η x) y := by
    have h1 := fun x => Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)
    have h2 := ProbabilityTheory.rnDeriv_measure_compProd_right μ κ η
    have h2' := Measure.ae_ae_of_ae_compProd (hac.ae_le h2)
    filter_upwards [hac_ae, h2'] with x hxa h2x
    filter_upwards [h2x, hxa.ae_le (h1 x)] with y hy2 hy1
    rw [hy2, hy1]
  have hllr_ae : ∀ᵐ x ∂μ, llr (κ x) (η x) =ᵐ[κ x] fun y => llr (μ ⊗ₘ κ) (μ ⊗ₘ η) (x, y) := by
    filter_upwards [hrn] with x hx
    filter_upwards [hx] with y hy
    unfold llr; rw [hy]
  have hint_comp := (Measure.integrable_compProd_iff hint.aestronglyMeasurable).mp hint
  have hfin_ae : ∀ᵐ x ∂μ, klDiv (κ x) (η x) ≠ ⊤ := by
    filter_upwards [hac_ae, hint_comp.1, hllr_ae] with x hxa hxi hxl
    exact klDiv_ne_top hxa ((integrable_congr hxl).mpr hxi)
  have hval_ae : ∀ᵐ x ∂μ, (klDiv (κ x) (η x)).toReal = ∫ y, llr (μ ⊗ₘ κ) (μ ⊗ₘ η) (x, y) ∂(κ x) := by
    filter_upwards [hac_ae, hllr_ae] with x hxa hxl
    have hmu : (κ x) Set.univ = (η x) Set.univ := measure_univ.trans measure_univ.symm
    rw [toReal_klDiv_of_measure_eq hxa hmu, integral_congr_ae hxl]
  have hint_kl : Integrable (fun x => (klDiv (κ x) (η x)).toReal) μ :=
    hint.integral_compProd.congr (hval_ae.mono fun x hx => hx.symm)
  have heq : ∫ x, (klDiv (κ x) (η x)).toReal ∂μ = (klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal := by
    have hmu : (μ ⊗ₘ κ) Set.univ = (μ ⊗ₘ η) Set.univ := measure_univ.trans measure_univ.symm
    rw [integral_congr_ae hval_ae, ← Measure.integral_compProd hint,
      toReal_klDiv_of_measure_eq hac hmu]
  exact ⟨hfin_ae, hint_kl, heq⟩

/-! ### Step 2: One-Arrow Conditional Transport via Kantorovich Duality + Talagrand `T₂` -/

set_option maxHeartbeats 400000 in
/-- Gaussian reverse-channel identity for `(L̃₂, T̃₂)`:
If `T̃₂ ~ N(0, B I_n)` and `L̃₂ | T̃₂ ~ N((vL/B) T̃₂, (s₂ vL / B) I_n)` (`0 < s₂ < B`, `vL = B - s₂`),
then `(L̃₂, T̃₂)` has the same joint law as `L̃₂ ~ N(0, vL I_n)` with `T̃₂ | L̃₂ ~ N(L̃₂, s₂ I_n)`. -/
lemma gaussian_joint_swap_eq {B s₂ : ℝ} (hB : 0 < B) (hs₂ : 0 < s₂) (hlt : s₂ < B) :
    let vL := B - s₂
    let lam := vL / B
    let wL := s₂ * vL / B
    ((gam n B) ⊗ₘ gaussKernel n lam wL).map Prod.swap =
      (gam n vL) ⊗ₘ gaussKernel n 1 s₂ := by
  intro vL lam wL
  have hvL : 0 < vL := by dsimp only [vL]; linarith
  have hwL : 0 < wL := by dsimp only [wL]; positivity
  have hdens1 : ((gam n B) ⊗ₘ gaussKernel n lam wL).map Prod.swap =
      (volume.prod volume).withDensity (fun p : V n × V n =>
        ENNReal.ofReal (gd B p.2 * gd wL (p.1 - lam • p.2))) := by
    refine Measure.ext fun s hs => ?_
    have hm1 : Measurable (s.indicator fun p : V n × V n =>
        ENNReal.ofReal (gd B p.2 * gd wL (p.1 - lam • p.2))) :=
      (((measurable_gd B).comp measurable_snd).mul
        ((measurable_gd wL).comp (measurable_fst.sub (measurable_snd.const_smul lam)))).ennreal_ofReal.indicator hs
    rw [Measure.map_apply measurable_swap hs, Measure.compProd_apply (measurable_swap hs),
      withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod_symm _ hm1.aemeasurable,
      lintegral_gam hB (Kernel.measurable_kernel_prodMk_left (measurable_swap hs))]
    refine lintegral_congr fun t => ?_
    have hms_t : MeasurableSet (Prod.mk t ⁻¹' (Prod.swap ⁻¹' s)) :=
      measurable_prodMk_left (measurable_swap hs)
    have hm_in : Measurable ((Prod.mk t ⁻¹' (Prod.swap ⁻¹' s)).indicator fun ℓ : V n =>
        ENNReal.ofReal (gd wL (ℓ - lam • t))) :=
      ((measurable_gd wL).comp (measurable_id.sub measurable_const)).ennreal_ofReal.indicator hms_t
    rw [gaussKernel_apply, gamShift_eq_withDensity (lam • t) hwL,
      withDensity_apply _ hms_t, ← lintegral_indicator hms_t, ← lintegral_mul_const _ hm_in]
    refine lintegral_congr fun ℓ => ?_
    by_cases h : (ℓ, t) ∈ s <;>
      simp [Set.indicator, h, ENNReal.ofReal_mul (gd_nonneg hB _), mul_comm]
  have hdens2 : (gam n vL) ⊗ₘ gaussKernel n 1 s₂ =
      (volume.prod volume).withDensity (fun p : V n × V n =>
        ENNReal.ofReal (gd vL p.1 * gd s₂ (p.2 - p.1))) := by
    refine Measure.ext fun s hs => ?_
    have hm2 : Measurable (s.indicator fun p : V n × V n =>
        ENNReal.ofReal (gd vL p.1 * gd s₂ (p.2 - p.1))) :=
      (((measurable_gd vL).comp measurable_fst).mul
        ((measurable_gd s₂).comp (measurable_snd.sub measurable_fst))).ennreal_ofReal.indicator hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ hm2.aemeasurable,
      lintegral_gam hvL (Kernel.measurable_kernel_prodMk_left hs)]
    refine lintegral_congr fun ℓ => ?_
    have hms_ℓ : MeasurableSet (Prod.mk ℓ ⁻¹' s) := measurable_prodMk_left hs
    have hm_in : Measurable ((Prod.mk ℓ ⁻¹' s).indicator fun t : V n =>
        ENNReal.ofReal (gd s₂ (t - ℓ))) :=
      ((measurable_gd s₂).comp (measurable_id.sub measurable_const)).ennreal_ofReal.indicator hms_ℓ
    rw [gaussKernel_apply, one_smul, gamShift_eq_withDensity ℓ hs₂,
      withDensity_apply _ hms_ℓ, ← lintegral_indicator hms_ℓ, ← lintegral_mul_const _ hm_in]
    refine lintegral_congr fun t => ?_
    by_cases h : (ℓ, t) ∈ s <;>
      simp [Set.indicator, h, ENNReal.ofReal_mul (gd_nonneg hvL _), mul_comm]
  rw [hdens1, hdens2]
  congr 1; funext p; congr 1
  refine Real.log_injOn_pos (Set.mem_Ioi.mpr (mul_pos (gd_pos hB _) (gd_pos hwL _)))
    (Set.mem_Ioi.mpr (mul_pos (gd_pos hvL _) (gd_pos hs₂ _))) ?_
  rw [Real.log_mul (gd_pos hB _).ne' (gd_pos hwL _).ne',
    Real.log_mul (gd_pos hvL _).ne' (gd_pos hs₂ _).ne',
    log_gd hB, log_gd hwL, log_gd hvL, log_gd hs₂]
  have hlz : lz n B + lz n wL = lz n vL + lz n s₂ := by
    unfold lz
    have hmul : (2 * π * B) * (2 * π * wL) = (2 * π * vL) * (2 * π * s₂) := by
      dsimp only [wL]; field_simp [hB.ne']
    have h1 := congrArg Real.log hmul
    rw [Real.log_mul (by positivity : 2 * π * B ≠ 0) (by positivity : 2 * π * wL ≠ 0),
      Real.log_mul (by positivity : 2 * π * vL ≠ 0) (by positivity : 2 * π * s₂ ≠ 0)] at h1
    have h2 := congrArg (fun x => (n : ℝ) / 2 * x) h1
    linarith
  have hquad : nsq p.2 / (2 * B) + nsq (p.1 - lam • p.2) / (2 * wL) =
      nsq p.1 / (2 * vL) + nsq (p.2 - p.1) / (2 * s₂) := by
    rw [nsq_sub, nsq_sub, dot_smul_right, nsq_smul, dot_comm p.2 p.1]
    dsimp only [lam, wL, vL]
    field_simp [hB.ne', hs₂.ne', hvL.ne']
    ring
  linarith

/-- **Lemma 3 Step 2**: Conditional transport inequality via Kantorovich duality + Talagrand `T₂`:
`W₂²(T₂, T₂*) ≤ 2 s₂ (D(T₂ ‖ G_B) - D(L₂ ‖ G_{B - s₂}))`. -/
theorem lemma_3_step2_W2 (hT2 : GaussianT2) (hK : KantorovichDuality)
    {B s₂ : ℝ} (hB : 0 < B) (hs₂ : 0 < s₂) (hlt : s₂ < B)
    (T₂ : Measure (V n)) [IsProbabilityMeasure T₂] (hT₂m : HasFinSecMom T₂)
    (hfin : klDiv T₂ (gam n B) ≠ ⊤) :
    let vL := B - s₂
    let lam := vL / B
    let wL := s₂ * vL / B
    let L₂ := smLaw (scaleM lam T₂) wL
    let T₂Star := smLaw L₂ s₂
    klDiv L₂ (gam n vL) ≠ ⊤ ∧
      W2Sq T₂ T₂Star ≤
        ENNReal.ofReal (2 * s₂ * ((klDiv T₂ (gam n B)).toReal - (klDiv L₂ (gam n vL)).toReal)) := by
  intro vL lam wL L₂ T₂Star
  have hvL : 0 < vL := by dsimp only [vL]; linarith
  have hwL : 0 < wL := by dsimp only [wL]; positivity
  haveI := isProb_scaleM T₂ lam
  haveI : IsProbabilityMeasure L₂ := isProb_smLaw (scaleM lam T₂) hwL
  haveI : IsProbabilityMeasure T₂Star := isProb_smLaw L₂ hs₂
  have hmL₂ : HasFinSecMom L₂ := hasFinSecMom_smLaw _ hwL (hasFinSecMom_scaleM T₂ lam hT₂m)
  have hmT₂Star : HasFinSecMom T₂Star := hasFinSecMom_smLaw L₂ hs₂ hmL₂
  let κ_fwd : Kernel (V n) (V n) := gaussKernel n lam wL
  let κ_bwd : Kernel (V n) (V n) := gaussKernel n 1 s₂
  let P_joint : Measure (V n × V n) := (T₂ ⊗ₘ κ_fwd).map Prod.swap
  haveI : IsProbabilityMeasure P_joint :=
    ⟨by unfold P_joint; rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩
  have hP_fst : P_joint.map Prod.fst = L₂ := by
    unfold P_joint
    rw [Measure.map_map measurable_fst measurable_swap]
    have hcomp : (Prod.fst ∘ Prod.swap : V n × V n → V n) = Prod.snd := rfl
    rw [hcomp]
    refine Measure.ext fun s hs => ?_
    have hm_s : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
    dsimp only [L₂]
    rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
      ← lintegral_indicator_one hs, lintegral_smLaw (scaleM lam T₂) hwL hm_s]
    unfold scaleM
    have hsc_lam : Measurable (fun t : V n => lam • t) := by fun_prop
    have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
    have hm_out : Measurable (fun x : V n => ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (x + z) ∂gam n wL) :=
      (hm_s.comp hadd).lintegral_prod_right'
    rw [lintegral_map hm_out hsc_lam]
    refine lintegral_congr fun t => ?_
    have hms_t : MeasurableSet (Prod.mk t ⁻¹' (Prod.snd ⁻¹' s)) := by
      convert hs using 1; ext z; rfl
    have hadd_t : Measurable (fun z : V n => lam • t + z) := measurable_const.add measurable_id
    simp only [κ_fwd, gaussKernel_apply, gamShift]
    rw [Measure.map_apply hadd_t hms_t, ← lintegral_indicator_one (hadd_t hms_t)]
    refine lintegral_congr fun z => ?_
    by_cases h : lam • t + z ∈ s <;> simp [Set.indicator, h]
  have hP_snd : P_joint.map Prod.snd = T₂ := by
    unfold P_joint
    rw [Measure.map_map measurable_snd measurable_swap]
    have hcomp : (Prod.snd ∘ Prod.swap : V n × V n → V n) = Prod.fst := rfl
    rw [hcomp, map_fst_compProd_eq]
  let κ_post : Kernel (V n) (V n) := condDistrib Prod.snd Prod.fst P_joint
  have hdisint : L₂ ⊗ₘ κ_post = P_joint := by
    have h := compProd_map_condDistrib (μ := P_joint) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hP_fst] at h
    simpa [κ_post, Measure.map_id] using h
  have hchain : klDiv L₂ (gam n vL) + klDiv (L₂ ⊗ₘ κ_post) (L₂ ⊗ₘ κ_bwd) = klDiv T₂ (gam n B) := by
    rw [← klDiv_compProd_eq_add L₂ (gam n vL) κ_post κ_bwd, hdisint, ← gaussian_joint_swap_eq hB hs₂ hlt]
    have hle1 : klDiv P_joint (((gam n B) ⊗ₘ κ_fwd).map Prod.swap) ≤ klDiv (T₂ ⊗ₘ κ_fwd) ((gam n B) ⊗ₘ κ_fwd) :=
      klDiv_map_le _ _ measurable_swap
    have hle2 : klDiv (T₂ ⊗ₘ κ_fwd) ((gam n B) ⊗ₘ κ_fwd) ≤ klDiv P_joint (((gam n B) ⊗ₘ κ_fwd).map Prod.swap) := by
      have h1 := klDiv_map_le P_joint (((gam n B) ⊗ₘ κ_fwd).map Prod.swap) measurable_swap
      unfold P_joint at h1
      rw [Measure.map_map measurable_swap measurable_swap, Measure.map_map measurable_swap measurable_swap] at h1
      simpa [Function.comp_def, Prod.swap_swap, Measure.map_id] using h1
    rw [le_antisymm hle1 hle2, klDiv_compProd_left]
  have hfin_L₂ : klDiv L₂ (gam n vL) ≠ ⊤ := by
    intro htop; rw [htop, top_add] at hchain; exact hfin hchain.symm
  have hfin_cond : klDiv (L₂ ⊗ₘ κ_post) (L₂ ⊗ₘ κ_bwd) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hchain; exact hfin hchain.symm
  have hdiff_eq : (klDiv (L₂ ⊗ₘ κ_post) (L₂ ⊗ₘ κ_bwd)).toReal =
      (klDiv T₂ (gam n B)).toReal - (klDiv L₂ (gam n vL)).toReal := by
    have hto := congrArg ENNReal.toReal hchain
    rw [ENNReal.toReal_add hfin_L₂ hfin_cond] at hto
    linarith
  have ⟨hfib_fin, hfib_int, hfib_eq⟩ := integral_toReal_klDiv_fiber L₂ κ_post κ_bwd hfin_cond
  have hC_nn : 0 ≤ 2 * s₂ * ((klDiv T₂ (gam n B)).toReal - (klDiv L₂ (gam n vL)).toReal) := by
    rw [← hdiff_eq]
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  refine ⟨hfin_L₂, hK.1 n T₂ T₂Star inferInstance inferInstance hT₂m hmT₂Star _ hC_nn ?_⟩
  intro φ ψ hφc hψc ⟨Mφ, hMφ⟩ ⟨Mψ, hMψ⟩ hcost
  have hpt : ∀ᵐ ℓ ∂L₂, ∫ x, φ x ∂(κ_post ℓ) + ∫ y, ψ y ∂(κ_bwd ℓ) ≤
      2 * s₂ * (klDiv (κ_post ℓ) (κ_bwd ℓ)).toReal := by
    filter_upwards [hfib_fin] with ℓ hℓ
    have hκ_eq : κ_bwd ℓ = gamShift n ℓ s₂ := by simp [κ_bwd, gaussKernel_apply]
    have hT2_ℓ : W2Sq (κ_post ℓ) (κ_bwd ℓ) ≤ ENNReal.ofReal (2 * s₂) * klDiv (κ_post ℓ) (κ_bwd ℓ) := by
      rw [hκ_eq]
      exact W2Sq_le_of_GaussianT2 hT2 hs₂ ℓ (κ_post ℓ) (by rwa [← hκ_eq])
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        ∫ x, φ x ∂(κ_post ℓ) + ∫ y, ψ y ∂(κ_bwd ℓ) ≤
          2 * s₂ * (klDiv (κ_post ℓ) (κ_bwd ℓ)).toReal + ε := by
      intro ε hε
      set C := 2 * s₂ * (klDiv (κ_post ℓ) (κ_bwd ℓ)).toReal
      have hC_lt : W2Sq (κ_post ℓ) (κ_bwd ℓ) < ENNReal.ofReal (C + ε) := by
        have h1 : ENNReal.ofReal (2 * s₂) * klDiv (κ_post ℓ) (κ_bwd ℓ) = ENNReal.ofReal C := by
          dsimp only [C]
          conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hℓ]
        have h2 : ENNReal.ofReal C < ENNReal.ofReal (C + ε) :=
          (ENNReal.ofReal_lt_ofReal_iff (by
            have : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg; linarith)).mpr (by linarith)
        exact lt_of_le_of_lt (hT2_ℓ.trans_eq h1) h2
      obtain ⟨c, ⟨cpl, hπ1, hπ2, rfl⟩, hc_lt⟩ := sInf_lt_iff.mp hC_lt
      haveI : IsProbabilityMeasure cpl := ⟨by
        have h := congrArg (fun m : Measure (V n) => m Set.univ) hπ1
        rw [Measure.map_apply measurable_fst MeasurableSet.univ, measure_univ] at h
        simpa using h⟩
      have hφ_int : Integrable φ (κ_post ℓ) :=
        (integrable_const Mφ).mono' hφc.aestronglyMeasurable (ae_of_all _ fun x => by simpa using hMφ x)
      have hψ_int : Integrable ψ (κ_bwd ℓ) :=
        (integrable_const Mψ).mono' hψc.aestronglyMeasurable (ae_of_all _ fun y => by simpa using hMψ y)
      have hφ1 : Integrable (fun p : V n × V n => φ p.1) cpl := by
        rw [← hπ1] at hφ_int
        exact (integrable_map_measure hφc.aestronglyMeasurable measurable_fst.aemeasurable).mp hφ_int
      have hψ2 : Integrable (fun p : V n × V n => ψ p.2) cpl := by
        rw [← hπ2] at hψ_int
        exact (integrable_map_measure hψc.aestronglyMeasurable measurable_snd.aemeasurable).mp hψ_int
      have hnsq_m : Measurable (fun p : V n × V n => nsq (p.1 - p.2)) :=
        measurable_nsq.comp (measurable_fst.sub measurable_snd)
      have hcost_int : Integrable (fun p : V n × V n => nsq (p.1 - p.2)) cpl := by
        refine ⟨hnsq_m.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => nsq_nonneg _)]
        exact lt_trans hc_lt ENNReal.ofReal_lt_top
      have h1 : ∫ x, φ x ∂(κ_post ℓ) = ∫ p, φ p.1 ∂cpl := by
        rw [← hπ1, integral_map measurable_fst.aemeasurable hφc.aestronglyMeasurable]
      have h2 : ∫ y, ψ y ∂(κ_bwd ℓ) = ∫ p, ψ p.2 ∂cpl := by
        rw [← hπ2, integral_map measurable_snd.aemeasurable hψc.aestronglyMeasurable]
      rw [h1, h2, ← integral_add hφ1 hψ2]
      calc ∫ p, (φ p.1 + ψ p.2) ∂cpl
          ≤ ∫ p, nsq (p.1 - p.2) ∂cpl := integral_mono (hφ1.add hψ2) hcost_int (fun p => hcost p.1 p.2)
        _ ≤ C + ε := by
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => nsq_nonneg _) hnsq_m.aestronglyMeasurable]
            exact ENNReal.toReal_le_of_le_ofReal (by
              have : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg; linarith) hc_lt.le
    by_contra hgt; push_neg at hgt
    set gap := (∫ x, φ x ∂(κ_post ℓ) + ∫ y, ψ y ∂(κ_bwd ℓ)) - 2 * s₂ * (klDiv (κ_post ℓ) (κ_bwd ℓ)).toReal
    have := hle_eps (gap / 2) (by dsimp only [gap]; linarith)
    dsimp only [gap] at this; linarith
  have hint_φ : Integrable (fun ℓ => ∫ x, φ x ∂(κ_post ℓ)) L₂ := by
    have hi : Integrable (fun p : V n × V n => φ p.2) (L₂ ⊗ₘ κ_post) :=
      (integrable_const Mφ).mono' (hφc.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa using hMφ p.2)
    exact hi.integral_compProd
  have hint_ψ : Integrable (fun ℓ => ∫ y, ψ y ∂(κ_bwd ℓ)) L₂ := by
    have hi : Integrable (fun p : V n × V n => ψ p.2) (L₂ ⊗ₘ κ_bwd) :=
      (integrable_const Mψ).mono' (hψc.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa using hMψ p.2)
    exact hi.integral_compProd
  have hmono := integral_mono_ae (hint_φ.add hint_ψ) (hfib_int.const_mul (2 * s₂)) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hint_φ hint_ψ, integral_const_mul, hfib_eq, hdiff_eq] at hmono
  have heq_φ : ∫ ℓ, ∫ x, φ x ∂(κ_post ℓ) ∂L₂ = ∫ x, φ x ∂T₂ := by
    have hi : Integrable (fun p : V n × V n => φ p.2) (L₂ ⊗ₘ κ_post) :=
      (integrable_const Mφ).mono' (hφc.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa using hMφ p.2)
    rw [← Measure.integral_compProd hi, hdisint, ← hP_snd,
      integral_map measurable_snd.aemeasurable hφc.aestronglyMeasurable]
  have heq_ψ : ∫ ℓ, ∫ y, ψ y ∂(κ_bwd ℓ) ∂L₂ = ∫ y, ψ y ∂T₂Star := by
    have hi : Integrable (fun p : V n × V n => ψ p.2) (L₂ ⊗ₘ κ_bwd) :=
      (integrable_const Mψ).mono' (hψc.comp continuous_snd).aestronglyMeasurable
        (ae_of_all _ fun p => by simpa using hMψ p.2)
    dsimp only [T₂Star]
    rw [← Measure.integral_compProd hi, ← compProd_map_snd_gaussKernel L₂ hs₂,
      integral_map measurable_snd.aemeasurable hψc.aestronglyMeasurable]
  rw [heq_φ, heq_ψ] at hmono
  exact hmono

/-! ### Step 4 Helper: Coupling Pushforward + Gaussian Smoothing -/

private lemma lemma_3_smooth_step (hK : KantorovichDuality)
    {b V₀ v Vσ : ℝ} (hV₀_pos : 0 < V₀) (hv_pos : 0 < v) (hVσ_eq : Vσ = V₀ + v)
    (μX T₂ T₂Star : Measure (V n))
    [IsProbabilityMeasure μX] [IsProbabilityMeasure T₂] [IsProbabilityMeasure T₂Star]
    (hmT₂ : HasFinSecMom T₂) (hmT₂S : HasFinSecMom T₂Star)
    {C_ep C_w : ℝ} (hCep : 0 ≤ C_ep) (hCw : 0 ≤ C_w)
    (hDA : klDiv (convM μX (scaleM b T₂Star)) (gam n V₀) ≤ ENNReal.ofReal C_ep)
    (hW : W2Sq T₂ T₂Star ≤ ENNReal.ofReal C_w) :
    (klDiv (smLaw (convM μX (scaleM b T₂)) v) (gam n Vσ)).toReal ≤
      C_ep + b ^ 2 * C_w / (2 * v) := by
  obtain ⟨πT, hπT_prob, hπT1, hπT2, hπT_cost⟩ :=
    hK.2 n T₂ T₂Star inferInstance inferInstance hmT₂ hmT₂S
  let fA : V n × (V n × V n) → V n × V n := fun q => (q.1 + b • q.2.1, q.1 + b • q.2.2)
  have hfA_m : Measurable fA :=
    (measurable_fst.add ((measurable_fst.comp measurable_snd).const_smul b)).prodMk
      (measurable_fst.add ((measurable_snd.comp measurable_snd).const_smul b))
  let πA := (μX.prod πT).map fA
  haveI : IsProbabilityMeasure πA := ⟨by rw [Measure.map_apply hfA_m MeasurableSet.univ]; simp⟩
  haveI := isProb_scaleM T₂ b
  haveI := isProb_scaleM T₂Star b
  haveI := isProb_convM μX (scaleM b T₂)
  haveI := isProb_convM μX (scaleM b T₂Star)
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  have hsc : Measurable (fun x : V n => b • x) := by fun_prop
  have hsc1 : Measurable (fun p : V n × V n => b • p.1) := by fun_prop
  have hsc2 : Measurable (fun p : V n × V n => b • p.2) := by fun_prop
  have hπA1 : πA.map Prod.fst = convM μX (scaleM b T₂) := by
    have h1 : (μX.prod πT).map (Prod.map id (fun p : V n × V n => b • p.1)) =
        μX.prod (scaleM b T₂) := by
      rw [← Measure.map_prod_map μX πT measurable_id hsc1, Measure.map_id]
      congr 1; unfold scaleM; rw [← hπT1, Measure.map_map hsc measurable_fst]; rfl
    unfold πA convM
    rw [Measure.map_map measurable_fst hfA_m, ← h1,
      Measure.map_map hadd (measurable_id.prodMap hsc1)]
    rfl
  have hπA2 : πA.map Prod.snd = convM μX (scaleM b T₂Star) := by
    have h2 : (μX.prod πT).map (Prod.map id (fun p : V n × V n => b • p.2)) =
        μX.prod (scaleM b T₂Star) := by
      rw [← Measure.map_prod_map μX πT measurable_id hsc2, Measure.map_id]
      congr 1; unfold scaleM; rw [← hπT2, Measure.map_map hsc measurable_snd]; rfl
    unfold πA convM
    rw [Measure.map_map measurable_snd hfA_m, ← h2,
      Measure.map_map hadd (measurable_id.prodMap hsc2)]
    rfl
  have hnsq_m : Measurable (fun p : V n × V n => nsq (p.1 - p.2)) :=
    measurable_nsq.comp (measurable_fst.sub measurable_snd)
  have hnsq_fA : Measurable (fun a : V n × V n × V n => ENNReal.ofReal (nsq ((fA a).1 - (fA a).2))) :=
    hnsq_m.ennreal_ofReal.comp hfA_m
  have hcostA : ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂πA ≤ ENNReal.ofReal (b ^ 2 * C_w) := by
    unfold πA
    rw [lintegral_map hnsq_m.ennreal_ofReal hfA_m, lintegral_prod _ hnsq_fA.aemeasurable]
    have hpt : ∀ x : V n, ∫⁻ p : V n × V n, ENNReal.ofReal (nsq ((x + b • p.1) - (x + b • p.2))) ∂πT =
        ENNReal.ofReal (b ^ 2) * ∫⁻ p : V n × V n, ENNReal.ofReal (nsq (p.1 - p.2)) ∂πT := fun x => by
      rw [← lintegral_const_mul _ hnsq_m.ennreal_ofReal]
      refine lintegral_congr fun p => ?_
      have hsub : (x + b • p.1) - (x + b • p.2) = b • (p.1 - p.2) := by
        rw [smul_sub]; abel
      rw [hsub, nsq_smul, ENNReal.ofReal_mul (sq_nonneg b)]
    dsimp only [fA]
    simp_rw [hpt]
    simp only [lintegral_const, measure_univ, mul_one, hπT_cost]
    calc ENNReal.ofReal (b ^ 2) * W2Sq T₂ T₂Star
        ≤ ENNReal.ofReal (b ^ 2) * ENNReal.ofReal C_w := by gcongr
      _ = ENNReal.ofReal (b ^ 2 * C_w) := (ENNReal.ofReal_mul (sq_nonneg b)).symm
  have hfinA : Integrable (fun p : V n × V n => nsq (p.1 - p.2)) πA := by
    refine ⟨hnsq_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => nsq_nonneg _)]
    exact lt_of_le_of_lt hcostA ENNReal.ofReal_lt_top
  have hsm := klDiv_gaussian_smoothing_le hV₀_pos hv_pos (convM μX (scaleM b T₂))
    (convM μX (scaleM b T₂Star)) πA hπA1 hπA2 hfinA
  rw [← hVσ_eq] at hsm
  have hint_le : ∫ p, nsq (p.1 - p.2) ∂πA ≤ b ^ 2 * C_w := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p => nsq_nonneg _) hnsq_m.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcostA
  have htot : klDiv (smLaw (convM μX (scaleM b T₂)) v) (gam n Vσ) ≤
      ENNReal.ofReal (C_ep + b ^ 2 * C_w / (2 * v)) := by
    calc klDiv (smLaw (convM μX (scaleM b T₂)) v) (gam n Vσ)
        ≤ klDiv (convM μX (scaleM b T₂Star)) (gam n V₀) +
            ENNReal.ofReal ((∫ p, nsq (p.1 - p.2) ∂πA) / (2 * v)) := hsm
      _ ≤ ENNReal.ofReal C_ep + ENNReal.ofReal (b ^ 2 * C_w / (2 * v)) :=
          add_le_add hDA (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hint_le (by positivity)))
      _ = ENNReal.ofReal (C_ep + b ^ 2 * C_w / (2 * v)) :=
          (ENNReal.ofReal_add hCep (by positivity)).symm
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

/-! ### Lemma 3: Case 1 (`s₂ = B`) and Case 2 (`s₂ < B`) for the KL Bound -/

private lemma lemma_3_KL_eq (hT2 : GaussianT2) (hK : KantorovichDuality)
    {P t s2 : ℝ} (hn : 0 < n) (hadm : TransportAdm P t s2)
    (μ₁ μ₂ : Measure (V n)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : HasFinSecMom μ₁) (hm₂ : HasFinSecMom μ₂)
    (hs₂_eq : (1 + t) ^ 2 - uParam P t = (1 - t) ^ 2 * (1 + P)) :
    let a := 1 + t
    let b := 1 - t
    let B := 1 + P
    let u := uParam P t
    let v := rSigma t s2 - u
    let Vσ := VSigma P t s2
    let α := alphaParam P t
    let d₁ := (klDiv (smLaw μ₁ 1) (gam n B)).toReal / (n : ℝ)
    let d₂ := (klDiv (smLaw μ₂ 1) (gam n B)).toReal / (n : ℝ)
    let ξu : Measure (V n) := if u = 0 then Measure.dirac 0 else gam n u
    let μX := convM (scaleM a μ₁) ξu
    (klDiv (smLaw (convM μX (scaleM b (smLaw μ₂ 1))) v) (gam n Vσ)).toReal / (n : ℝ) ≤
      α * d₁ + ((a ^ 2 - u) / v) * d₂ := by
  intro a b B u v Vσ α d₁ d₂ ξu μX
  have hfeas := deficit_step1_feasibility hadm
  rcases hadm with ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hv_pos : 0 < v := by dsimp only [v, u]; linarith [hfeas.u_lt_r]
  set V₀ := V0Param P t
  have hV₀_pos : 0 < V₀ := hfeas.V0_pos
  have hVσ_eq : Vσ = V₀ + v := by
    dsimp only [Vσ, V₀, v, VSigma, V0Param, rSigma, u, a, b]; ring
  set T₁ := smLaw μ₁ 1
  set T₂ := smLaw μ₂ 1
  haveI := isProb_scaleM μ₁ a
  haveI : IsProbabilityMeasure T₁ := isProb_smLaw μ₁ one_pos
  haveI : IsProbabilityMeasure T₂ := isProb_smLaw μ₂ one_pos
  haveI : IsProbabilityMeasure ξu := by dsimp only [ξu]; split_ifs <;> infer_instance
  haveI : IsProbabilityMeasure μX := isProb_convM (scaleM a μ₁) ξu
  have hmT₂ : HasFinSecMom T₂ := hasFinSecMom_smLaw μ₂ one_pos hm₂
  have ⟨hfin1, hkl1⟩ := klDiv_smLaw_gam μ₁ hB_pos one_pos hm₁
  have ⟨hfin2, _⟩ := klDiv_smLaw_gam μ₂ hB_pos one_pos hm₂
  have hd₁_nn : 0 ≤ d₁ := div_nonneg ENNReal.toReal_nonneg hn_pos.le
  have hd₂_nn : 0 ≤ d₂ := div_nonneg ENNReal.toReal_nonneg hn_pos.le
  have hV₀_eq : V₀ = a ^ 2 * B := by
    dsimp only [V₀, V0Param, B, u, a, b] at *; linarith
  have hα_eq : α = 1 := by
    dsimp only [α, alphaParam]; rw [← hV₀_eq, div_self hV₀_pos.ne']
  have hAStar_eq : convM μX (scaleM b (gam n B)) = smLaw (scaleM a μ₁) (a ^ 2) := by
    have hubB : u + b ^ 2 * B = a ^ 2 := by dsimp only [a, b, B, u] at *; linarith
    rw [smLaw_eq_map (scaleM a μ₁) (sq_pos_of_pos ha_pos)]
    change convM (convM (scaleM a μ₁) ξu) (scaleM b (gam n B)) = convM (scaleM a μ₁) (gam n (a ^ 2))
    rw [scaleM_gam b hB_pos, convM_assoc]
    congr 1
    dsimp only [ξu]
    split_ifs with hu0
    · rw [dirac_zero_convM, show b ^ 2 * B = a ^ 2 by linarith]
    · have hu_pos : 0 < u := lt_of_le_of_ne hfeas.u_nonneg (Ne.symm hu0)
      rw [convM_gam hu_pos (by positivity), hubB]
  have hDA_le : klDiv (convM μX (scaleM b (gam n B))) (gam n V₀) ≤ ENNReal.ofReal ((n : ℝ) * d₁) := by
    rw [hAStar_eq, hV₀_eq]
    have hkl_sc := klDiv_smLaw_gam (scaleM a μ₁) (mul_pos (sq_pos_of_pos ha_pos) hB_pos)
      (sq_pos_of_pos ha_pos) (hasFinSecMom_scaleM μ₁ a hm₁)
    have hkl_eq : (klDiv (smLaw (scaleM a μ₁) (a ^ 2)) (gam n (a ^ 2 * B))).toReal = (n : ℝ) * d₁ := by
      have hde := diffEnt_scale μ₁ ha_pos.ne' one_pos hm₁
      rw [mul_one, abs_of_pos ha_pos] at hde
      rw [hkl_sc.2, secMom_smLaw _ (sq_pos_of_pos ha_pos) (hasFinSecMom_scaleM μ₁ a hm₁),
        secMom_scaleM, hde]
      dsimp only [d₁]
      rw [mul_div_cancel₀ _ hn_pos.ne', hkl1, secMom_smLaw μ₁ one_pos hm₁, mul_one]
      have hge : gaussEnt n (a ^ 2 * B) = gaussEnt n B + (n : ℝ) * Real.log a := by
        unfold gaussEnt
        have h1 : 2 * π * Real.exp 1 * (a ^ 2 * B) = (2 * π * Real.exp 1 * B) * a ^ 2 := by ring
        rw [h1, Real.log_mul (by positivity) (sq_pos_of_pos ha_pos).ne', Real.log_pow]
        norm_num; ring
      rw [hge]; field_simp [ha_pos.ne', hB_pos.ne']; ring
    rw [← hkl_eq, ENNReal.ofReal_toReal hkl_sc.1]
  have hW_le : W2Sq T₂ (gam n B) ≤ ENNReal.ofReal (2 * B * ((n : ℝ) * d₂)) := by
    have h := W2Sq_le_of_GaussianT2 hT2 hB_pos 0 T₂ (by simpa [gamShift_zero] using hfin2)
    rw [gamShift_zero] at h
    refine h.trans_eq ?_
    dsimp only [d₂, T₂]
    rw [mul_div_cancel₀ _ hn_pos.ne']
    conv_rhs => rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin2]
  have hsm := lemma_3_smooth_step hK hV₀_pos hv_pos hVσ_eq μX T₂ (gam n B) hmT₂ (hasFinSecMom_gam B)
    (by positivity) (by positivity) hDA_le hW_le
  rw [div_le_iff₀ hn_pos, hα_eq, one_mul]
  have hrhs : (n : ℝ) * d₁ + b ^ 2 * (2 * B * ((n : ℝ) * d₂)) / (2 * v) =
      (d₁ + (a ^ 2 - u) / v * d₂) * (n : ℝ) := by
    have h1 : b ^ 2 * (2 * B * ((n : ℝ) * d₂)) / (2 * v) = (b ^ 2 * B) / v * d₂ * (n : ℝ) := by
      field_simp [hv_pos.ne']
    rw [h1, show b ^ 2 * B = a ^ 2 - u by dsimp only [a, b, B, u] at *; linarith]; ring
  linarith

private lemma lemma_3_KL_lt (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality)
    {P t s2 : ℝ} (hn : 0 < n) (hadm : TransportAdm P t s2)
    (μ₁ μ₂ : Measure (V n)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : HasFinSecMom μ₁) (hm₂ : HasFinSecMom μ₂)
    (hc₂ : meanVec μ₂ = 0)
    (hs₂_lt : ((1 + t) ^ 2 - uParam P t) / (1 - t) ^ 2 < 1 + P) :
    let a := 1 + t
    let b := 1 - t
    let B := 1 + P
    let u := uParam P t
    let v := rSigma t s2 - u
    let Vσ := VSigma P t s2
    let α := alphaParam P t
    let d₁ := (klDiv (smLaw μ₁ 1) (gam n B)).toReal / (n : ℝ)
    let d₂ := (klDiv (smLaw μ₂ 1) (gam n B)).toReal / (n : ℝ)
    let ξu : Measure (V n) := if u = 0 then Measure.dirac 0 else gam n u
    let μX := convM (scaleM a μ₁) ξu
    (klDiv (smLaw (convM μX (scaleM b (smLaw μ₂ 1))) v) (gam n Vσ)).toReal / (n : ℝ) ≤
      α * d₁ + ((a ^ 2 - u) / v) * d₂ := by
  intro a b B u v Vσ α d₁ d₂ ξu μX
  have hfeas := deficit_step1_feasibility hadm
  rcases hadm with ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hv_pos : 0 < v := by dsimp only [v, u]; linarith [hfeas.u_lt_r]
  set s₂ := (a ^ 2 - u) / b ^ 2
  have hs₂_pos : 0 < s₂ := hfeas.s2p_pos
  set V₀ := V0Param P t
  have hV₀_pos : 0 < V₀ := hfeas.V0_pos
  have hVσ_eq : Vσ = V₀ + v := by
    dsimp only [Vσ, V₀, v, VSigma, V0Param, rSigma, u, a, b]; ring
  set T₁ := smLaw μ₁ 1
  set T₂ := smLaw μ₂ 1
  set δ₁ := (gaussEnt n B - diffEnt μ₁ 1) / (n : ℝ)
  set Δ₁ := P - secMom μ₁ / (n : ℝ)
  set Δ₂ := P - secMom μ₂ / (n : ℝ)
  haveI := isProb_scaleM μ₁ a
  haveI : IsProbabilityMeasure T₁ := isProb_smLaw μ₁ one_pos
  haveI : IsProbabilityMeasure T₂ := isProb_smLaw μ₂ one_pos
  haveI : IsProbabilityMeasure ξu := by dsimp only [ξu]; split_ifs <;> infer_instance
  haveI : IsProbabilityMeasure μX := isProb_convM (scaleM a μ₁) ξu
  have hmT₂ : HasFinSecMom T₂ := hasFinSecMom_smLaw μ₂ one_pos hm₂
  have ⟨_, hkl1⟩ := klDiv_smLaw_gam μ₁ hB_pos one_pos hm₁
  have ⟨hfin2, _⟩ := klDiv_smLaw_gam μ₂ hB_pos one_pos hm₂
  have hd₁_nn : 0 ≤ d₁ := div_nonneg ENNReal.toReal_nonneg hn_pos.le
  have hδ₁_eq : δ₁ = d₁ + Δ₁ / (2 * B) := by
    dsimp only [δ₁, d₁, Δ₁]
    rw [hkl1, secMom_smLaw μ₁ one_pos hm₁, mul_one]
    field_simp [hn_pos.ne', hB_pos.ne']; ring
  set vL := B - s₂
  set lam := vL / B
  set wL := s₂ * vL / B
  have hvL : 0 < vL := by dsimp only [vL]; linarith
  have hwL : 0 < wL := by dsimp only [wL]; positivity
  have hlam_pos : 0 < lam := div_pos hvL hB_pos
  let L₂ := smLaw (scaleM lam T₂) wL
  let T₂Star := smLaw L₂ s₂
  haveI := isProb_scaleM T₂ lam
  haveI := isProb_scaleM μ₂ lam
  haveI := isProb_scaleM (scaleM lam μ₂) b
  haveI : IsProbabilityMeasure L₂ := isProb_smLaw (scaleM lam T₂) hwL
  haveI : IsProbabilityMeasure T₂Star := isProb_smLaw L₂ hs₂_pos
  have hmL₂ : HasFinSecMom L₂ := hasFinSecMom_smLaw _ hwL (hasFinSecMom_scaleM T₂ lam hmT₂)
  have hmT₂Star : HasFinSecMom T₂Star := hasFinSecMom_smLaw L₂ hs₂_pos hmL₂
  have ⟨hfin_L₂, hW_le⟩ := lemma_3_step2_W2 hT2 hK hB_pos hs₂_pos hs₂_lt T₂ hmT₂ hfin2
  set c₂ := (klDiv L₂ (gam n vL)).toReal / (n : ℝ)
  have hc₂_nn : 0 ≤ c₂ := div_nonneg ENNReal.toReal_nonneg hn_pos.le
  have hc₂_le_d₂ : c₂ ≤ d₂ := by
    have h1 : klDiv L₂ (gam n vL) ≤ klDiv T₂ (gam n B) := by
      have hmap1 : (T₂ ⊗ₘ gaussKernel n lam wL).map Prod.snd = L₂ := by
        refine Measure.ext fun s hs => ?_
        have hm_s : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
        dsimp only [L₂]
        rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
          ← lintegral_indicator_one hs, lintegral_smLaw (scaleM lam T₂) hwL hm_s]
        unfold scaleM
        have hsc_lam : Measurable (fun t : V n => lam • t) := by fun_prop
        have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
        have hm_out : Measurable (fun x : V n => ∫⁻ z : V n, s.indicator (1 : V n → ℝ≥0∞) (x + z) ∂gam n wL) :=
          (hm_s.comp hadd).lintegral_prod_right'
        rw [lintegral_map hm_out hsc_lam]
        refine lintegral_congr fun t => ?_
        have hms_t : MeasurableSet (Prod.mk t ⁻¹' (Prod.snd ⁻¹' s)) := by
          convert hs using 1; ext z; rfl
        have hadd_t : Measurable (fun z : V n => lam • t + z) := measurable_const.add measurable_id
        simp only [gaussKernel_apply, gamShift]
        rw [Measure.map_apply hadd_t hms_t, ← lintegral_indicator_one (hadd_t hms_t)]
        refine lintegral_congr fun z => ?_
        by_cases h : lam • t + z ∈ s <;> simp [Set.indicator, h]
      have hmap2 : ((gam n B) ⊗ₘ gaussKernel n lam wL).map Prod.snd = gam n vL := by
        have hsw := congrArg (Measure.map Prod.fst) (gaussian_joint_swap_eq (n := n) hB_pos hs₂_pos hs₂_lt)
        rw [Measure.map_map measurable_fst measurable_swap, map_fst_compProd_eq] at hsw
        exact hsw
      rw [← hmap1, ← hmap2]
      exact (klDiv_map_le _ _ measurable_snd).trans_eq (klDiv_compProd_left T₂ (gam n B) _)
    exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin2 h1) hn_pos.le
  set vL_in := lam ^ 2 + wL
  have hvL_in : 0 < vL_in := add_pos (sq_pos_of_pos hlam_pos) hwL
  have hL₂_eq : L₂ = smLaw (scaleM lam μ₂) vL_in := by
    have hsc_T2 : scaleM lam T₂ = smLaw (scaleM lam μ₂) (lam ^ 2) := by
      unfold T₂
      rw [smLaw_eq_map μ₂ one_pos, smLaw_eq_map (scaleM lam μ₂) (sq_pos_of_pos hlam_pos)]
      change scaleM lam (convM μ₂ (gam n 1)) = convM (scaleM lam μ₂) (gam n (lam ^ 2))
      rw [scaleM_convM, scaleM_gam lam one_pos, mul_one]
    dsimp only [L₂, vL_in]
    haveI : IsProbabilityMeasure (smLaw (scaleM lam μ₂) (lam ^ 2)) :=
      isProb_smLaw (scaleM lam μ₂) (sq_pos_of_pos hlam_pos)
    rw [hsc_T2, smLaw_eq_map _ hwL, smLaw_eq_map _ (sq_pos_of_pos hlam_pos),
      smLaw_eq_map _ (add_pos (sq_pos_of_pos hlam_pos) hwL)]
    change convM (convM (scaleM lam μ₂) (gam n (lam ^ 2))) (gam n wL) =
      convM (scaleM lam μ₂) (gam n (lam ^ 2 + wL))
    rw [convM_assoc, convM_gam (sq_pos_of_pos hlam_pos) hwL]
  haveI : IsProbabilityMeasure (smLaw (scaleM lam μ₂) vL_in) := isProb_smLaw (scaleM lam μ₂) hvL_in
  haveI := isProb_convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))
  have hAStar_eq : convM μX (scaleM b T₂Star) =
      smLaw (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) (a ^ 2 + b ^ 2 * vL_in) := by
    have hub_s2 : u + b ^ 2 * s₂ = a ^ 2 := by
      dsimp only [s₂]; field_simp [(sq_pos_of_pos hb_pos).ne']; ring
    have hT2S_eq : scaleM b T₂Star =
        convM (scaleM b (scaleM lam μ₂)) (gam n (b ^ 2 * vL_in + b ^ 2 * s₂)) := by
      dsimp only [T₂Star]
      rw [hL₂_eq, smLaw_eq_map _ hs₂_pos, smLaw_eq_map _ hvL_in]
      change scaleM b (convM (convM (scaleM lam μ₂) (gam n vL_in)) (gam n s₂)) = _
      rw [convM_assoc, convM_gam hvL_in hs₂_pos, scaleM_convM,
        scaleM_gam b (add_pos hvL_in hs₂_pos), mul_add]
    rw [smLaw_eq_map _ (by positivity)]
    change convM (convM (scaleM a μ₁) ξu) (scaleM b T₂Star) =
      convM (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) (gam n (a ^ 2 + b ^ 2 * vL_in))
    rw [hT2S_eq]
    haveI := isProb_convM (scaleM b (scaleM lam μ₂)) (gam n (b ^ 2 * vL_in + b ^ 2 * s₂))
    haveI := isProb_convM ξu (gam n (b ^ 2 * vL_in + b ^ 2 * s₂))
    rw [convM_assoc, ← convM_assoc ξu (scaleM b (scaleM lam μ₂)) _,
      convM_comm ξu (scaleM b (scaleM lam μ₂)),
      convM_assoc (scaleM b (scaleM lam μ₂)) ξu _,
      ← convM_assoc (scaleM a μ₁) (scaleM b (scaleM lam μ₂)) _]
    congr 1
    dsimp only [ξu]
    split_ifs with hu0
    · rw [dirac_zero_convM, show b ^ 2 * vL_in + b ^ 2 * s₂ = a ^ 2 + b ^ 2 * vL_in by linarith]
    · have hu_pos : 0 < u := lt_of_le_of_ne hfeas.u_nonneg (Ne.symm hu0)
      rw [convM_gam hu_pos (by positivity),
        show u + (b ^ 2 * vL_in + b ^ 2 * s₂) = a ^ 2 + b ^ 2 * vL_in by linarith]
  have hm_blm2 : HasFinSecMom (scaleM b (scaleM lam μ₂)) :=
    hasFinSecMom_scaleM _ b (hasFinSecMom_scaleM μ₂ lam hm₂)
  have hepi := hEPI n (scaleM a μ₁) (scaleM b (scaleM lam μ₂)) hn
    (isProb_scaleM μ₁ a) (isProb_scaleM _ b)
    (hasFinSecMom_scaleM μ₁ a hm₁) hm_blm2
    (a ^ 2) (b ^ 2 * vL_in) (sq_pos_of_pos ha_pos) (by positivity)
  rw [show a ^ 2 = a ^ 2 * 1 by ring, entPower_scale hn μ₁ ha_pos.ne' one_pos hm₁,
    entPower_scale hn (scaleM lam μ₂) hb_pos.ne' hvL_in (hasFinSecMom_scaleM μ₂ lam hm₂)] at hepi
  set γ₂ := (gaussEnt n vL - diffEnt (scaleM lam μ₂) vL_in) / (n : ℝ)
  have hNT1 : entPower n μ₁ 1 = B * Real.exp (-2 * δ₁) := by
    unfold entPower; dsimp only [δ₁]
    have hgB : (2 * π * Real.exp 1)⁻¹ = B * Real.exp (-(2 / (n : ℝ) * gaussEnt n B)) := by
      unfold gaussEnt
      have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * B)) =
          Real.log (2 * π * Real.exp 1 * B) := by field_simp [hn_pos.ne']
      rw [h1, Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hB_pos.ne']
    rw [hgB, mul_assoc, ← Real.exp_add]; congr 2; field_simp [hn_pos.ne']; ring
  have hNL2 : entPower n (scaleM lam μ₂) vL_in = vL * Real.exp (-2 * γ₂) := by
    unfold entPower; dsimp only [γ₂]
    have hgvL : (2 * π * Real.exp 1)⁻¹ = vL * Real.exp (-(2 / (n : ℝ) * gaussEnt n vL)) := by
      unfold gaussEnt
      have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * vL)) =
          Real.log (2 * π * Real.exp 1 * vL) := by field_simp [hn_pos.ne']
      rw [h1, Real.exp_neg, Real.exp_log (by positivity)]; field_simp [hvL.ne']
    rw [hgvL, mul_assoc, ← Real.exp_add]; congr 2; field_simp [hn_pos.ne']; ring
  have hV0_def : V₀ = a ^ 2 * B + b ^ 2 * vL := by
    have hb2s2 : b ^ 2 * s₂ = a ^ 2 - u := by
      dsimp only [s₂]; field_simp [(sq_pos_of_pos hb_pos).ne']
    dsimp only [V₀, V0Param, vL, B, u, a, b] at *
    linarith
  have hα_def : α = a ^ 2 * B / V₀ := rfl
  have h1mα : 1 - α = b ^ 2 * vL / V₀ := by
    rw [hα_def, hV0_def]; field_simp [hV₀_pos.ne']; ring
  have hjensen : V₀ * Real.exp (-2 * (α * δ₁ + (1 - α) * γ₂)) ≤
      a ^ 2 * entPower n μ₁ 1 + b ^ 2 * entPower n (scaleM lam μ₂) vL_in := by
    rw [hNT1, hNL2]
    have hcomb : a ^ 2 * (B * Real.exp (-2 * δ₁)) + b ^ 2 * (vL * Real.exp (-2 * γ₂)) =
        V₀ * (α * Real.exp (-2 * δ₁) + (1 - α) * Real.exp (-2 * γ₂)) := by
      rw [h1mα, hα_def]; field_simp [hV₀_pos.ne']
    rw [hcomb]
    refine mul_le_mul_of_nonneg_left ?_ hV₀_pos.le
    have hcvx := convexOn_exp.2 (Set.mem_univ (-2 * δ₁)) (Set.mem_univ (-2 * γ₂))
      hfeas.alpha_pos.le (by linarith [hfeas.alpha_le_one]) (by ring : α + (1 - α) = 1)
    simp only [smul_eq_mul] at hcvx
    convert hcvx using 2; ring
  have hNAStar : V₀ * Real.exp (-2 * (α * δ₁ + (1 - α) * γ₂)) ≤
      entPower n (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) (a ^ 2 + b ^ 2 * vL_in) := by
    rw [mul_one] at hepi
    exact hjensen.trans hepi
  have hEntAStar : (gaussEnt n V₀ - diffEnt (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂)))
      (a ^ 2 + b ^ 2 * vL_in)) / (n : ℝ) ≤ α * δ₁ + (1 - α) * γ₂ := by
    have hlog := Real.log_le_log (by positivity) hNAStar
    unfold entPower at hlog
    rw [Real.log_mul hV₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog
    unfold gaussEnt
    rw [show Real.log (2 * π * Real.exp 1 * V₀) = Real.log (2 * π * Real.exp 1) + Real.log V₀ from
      Real.log_mul (by positivity) hV₀_pos.ne']
    field_simp [hn_pos.ne'] at hlog ⊢
    linarith
  have hvL_split : vL = lam ^ 2 * P + vL_in := by
    dsimp only [vL_in, lam, wL, vL, B]
    field_simp [hB_pos.ne']; ring
  have hΔ2' : (n : ℝ) * Δ₂ = (n : ℝ) * P - secMom μ₂ := by
    dsimp only [Δ₂]; field_simp [hn_pos.ne']
  have hγ₂_eq : γ₂ = c₂ + vL / (2 * B ^ 2) * Δ₂ := by
    have hklL := (klDiv_smLaw_gam (scaleM lam μ₂) hvL hvL_in (hasFinSecMom_scaleM μ₂ lam hm₂)).2
    rw [secMom_smLaw (scaleM lam μ₂) hvL_in (hasFinSecMom_scaleM μ₂ lam hm₂), secMom_scaleM,
      ← hL₂_eq] at hklL
    dsimp only [γ₂, c₂]
    rw [hklL]
    have hnum : (n : ℝ) * vL - (lam ^ 2 * secMom μ₂ + (n : ℝ) * vL_in) = lam ^ 2 * ((n : ℝ) * Δ₂) := by
      rw [hvL_split, hΔ2']; ring
    rw [hnum]
    have hcoeff : lam ^ 2 / (2 * vL) = vL / (2 * B ^ 2) := by
      dsimp only [lam]; field_simp [hvL.ne', hB_pos.ne']
    have h1 : lam ^ 2 * ((n : ℝ) * Δ₂) / (2 * vL) / (n : ℝ) = lam ^ 2 / (2 * vL) * Δ₂ := by
      field_simp [hn_pos.ne', hvL.ne']
    rw [sub_div (gaussEnt n vL - diffEnt (scaleM lam μ₂) vL_in), h1, hcoeff]; ring
  have hm_conv : HasFinSecMom (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) :=
    hasFinSecMom_convM _ _ (hasFinSecMom_scaleM μ₁ a hm₁) hm_blm2
  have hsec_AStar : secMom (smLaw (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) (a ^ 2 + b ^ 2 * vL_in)) =
      (n : ℝ) * V₀ - a ^ 2 * ((n : ℝ) * Δ₁) - b ^ 2 * lam ^ 2 * ((n : ℝ) * Δ₂) := by
    rw [secMom_smLaw _ (by positivity) hm_conv,
      secMom_convM_zero_mean _ _ (hasFinSecMom_scaleM μ₁ a hm₁) hm_blm2
        (meanVec_scaleM b _ (meanVec_scaleM lam μ₂ hc₂)),
      secMom_scaleM, secMom_scaleM, secMom_scaleM]
    have hV0_split : V₀ = a ^ 2 * P + b ^ 2 * lam ^ 2 * P + (a ^ 2 + b ^ 2 * vL_in) := by
      rw [hV0_def, hvL_split]; dsimp only [B]; ring
    have hΔ1' : (n : ℝ) * Δ₁ = (n : ℝ) * P - secMom μ₁ := by
      dsimp only [Δ₁]; field_simp [hn_pos.ne']
    rw [hV0_split, hΔ1', hΔ2']; ring
  have hklA := klDiv_smLaw_gam (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂)))
    (v := V₀) (w := a ^ 2 + b ^ 2 * vL_in) hV₀_pos (by positivity) hm_conv
  have hDA_real : (klDiv (convM μX (scaleM b T₂Star)) (gam n V₀)).toReal ≤
      (n : ℝ) * (α * d₁ + (1 - α) * c₂) := by
    rw [hAStar_eq, hklA.2, hsec_AStar]
    have hcancel : ((n : ℝ) * V₀ - ((n : ℝ) * V₀ - a ^ 2 * ((n : ℝ) * Δ₁) - b ^ 2 * lam ^ 2 * ((n : ℝ) * Δ₂))) / (2 * V₀) =
        (n : ℝ) * (α * (Δ₁ / (2 * B)) + (1 - α) * (vL / (2 * B ^ 2) * Δ₂)) := by
      rw [h1mα, hα_def]; dsimp only [lam]
      field_simp [hV₀_pos.ne', hB_pos.ne']; ring
    rw [hcancel]
    have h1 : gaussEnt n V₀ - diffEnt (convM (scaleM a μ₁) (scaleM b (scaleM lam μ₂))) (a ^ 2 + b ^ 2 * vL_in) ≤
        (n : ℝ) * (α * δ₁ + (1 - α) * γ₂) := by
      have := (div_le_iff₀ hn_pos).mp hEntAStar; linarith
    rw [hδ₁_eq, hγ₂_eq] at h1
    linarith
  have hDA_le : klDiv (convM μX (scaleM b T₂Star)) (gam n V₀) ≤
      ENNReal.ofReal ((n : ℝ) * (α * d₁ + (1 - α) * c₂)) := by
    rw [hAStar_eq] at hDA_real ⊢
    rw [← ENNReal.ofReal_toReal hklA.1]
    exact ENNReal.ofReal_le_ofReal hDA_real
  have hW_le' : W2Sq T₂ T₂Star ≤ ENNReal.ofReal (2 * s₂ * ((n : ℝ) * (d₂ - c₂))) := by
    refine hW_le.trans_eq ?_
    congr 1; dsimp only [d₂, c₂, T₂, L₂, vL, lam, wL]; field_simp [hn_pos.ne']
  have hsm := lemma_3_smooth_step hK hV₀_pos hv_pos hVσ_eq μX T₂ T₂Star hmT₂ hmT₂Star
    (mul_nonneg hn_pos.le (add_nonneg (mul_nonneg hfeas.alpha_pos.le hd₁_nn)
      (mul_nonneg (by linarith [hfeas.alpha_le_one]) hc₂_nn)))
    (mul_nonneg (by positivity) (mul_nonneg hn_pos.le (by linarith)))
    hDA_le hW_le'
  rw [div_le_iff₀ hn_pos]
  have hb2s2 : b ^ 2 * s₂ = a ^ 2 - u := by
    dsimp only [s₂]; field_simp [(sq_pos_of_pos hb_pos).ne']
  have hcomb : (n : ℝ) * (α * d₁ + (1 - α) * c₂) + b ^ 2 * (2 * s₂ * ((n : ℝ) * (d₂ - c₂))) / (2 * v) =
      (α * d₁ + (a ^ 2 - u) / v * d₂ + (1 - α - (a ^ 2 - u) / v) * c₂) * (n : ℝ) := by
    have h1 : b ^ 2 * (2 * s₂ * ((n : ℝ) * (d₂ - c₂))) / (2 * v) =
        (b ^ 2 * s₂) / v * (d₂ - c₂) * (n : ℝ) := by field_simp [hv_pos.ne']
    rw [h1, hb2s2]; ring
  have hdrop : (1 - α - (a ^ 2 - u) / v) * c₂ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hfeas.alpha_pos, hfeas.ratio_gt_one]) hc₂_nn
  have hdrop_n : (1 - α - (a ^ 2 - u) / v) * c₂ * (n : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hdrop hn_pos.le
  linarith only [hsm, hcomb, hdrop_n]

/-! ### Lemma 3: Full Assembly (eq. (15)) -/

/-- **Lemma 3 (`lem:deficit`, eq. (15))**:
For `n > 0`, admissible `(P, t, s2)`, and independent zero-mean `X₁ ~ μ₁, X₂ ~ μ₂` with
`(1/n) E[‖Xᵢ‖²] ≤ P`,
`(h(G_{V_σ}) - h(a X₁ + b X₂ + √s2 Z)) / n ≤ α δ₁ + ((a² - u) / (r_σ - u)) δ₂`. -/
theorem lemma_3_deficit (hEPI : ShannonEPI) (hT2 : GaussianT2) (hK : KantorovichDuality)
    {P t s2 : ℝ} (hn : 0 < n) (hadm : TransportAdm P t s2)
    (μ₁ μ₂ : Measure (V n)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hm₁ : HasFinSecMom μ₁) (hm₂ : HasFinSecMom μ₂)
    (hp₁ : secMom μ₁ ≤ n * P) (hp₂ : secMom μ₂ ≤ n * P)
    (hc₁ : meanVec μ₁ = 0) (hc₂ : meanVec μ₂ = 0) :
    let a := 1 + t
    let b := 1 - t
    let B := 1 + P
    let δ₁ := (gaussEnt n B - diffEnt μ₁ 1) / (n : ℝ)
    let δ₂ := (gaussEnt n B - diffEnt μ₂ 1) / (n : ℝ)
    (gaussEnt n (VSigma P t s2) - diffEnt (convM (scaleM a μ₁) (scaleM b μ₂)) s2) / (n : ℝ) ≤
      alphaParam P t * δ₁ +
        ((a ^ 2 - uParam P t) / (rSigma t s2 - uParam P t)) * δ₂ := by
  intro a b B δ₁ δ₂
  have hfeas := deficit_step1_feasibility hadm
  rcases hadm with ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := by dsimp only [B]; linarith
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hs2_pos : 0 < s2 := by linarith
  set u := uParam P t
  set rσ := rSigma t s2
  set v := rσ - u
  have hv_pos : 0 < v := by dsimp only [v, rσ, u]; linarith [hfeas.u_lt_r]
  set s₂ := (a ^ 2 - u) / b ^ 2
  set Vσ := VSigma P t s2
  set α := alphaParam P t
  have hVσ_pos : 0 < Vσ := by linarith [hfeas.V0_pos, hfeas.V0_lt_Vs]
  set T₁ := smLaw μ₁ 1
  set T₂ := smLaw μ₂ 1
  haveI := isProb_scaleM μ₁ a
  haveI := isProb_scaleM μ₂ b
  haveI : IsProbabilityMeasure T₁ := isProb_smLaw μ₁ one_pos
  haveI : IsProbabilityMeasure T₂ := isProb_smLaw μ₂ one_pos
  haveI := isProb_scaleM T₂ b
  have ⟨_, hkl1⟩ := klDiv_smLaw_gam μ₁ hB_pos one_pos hm₁
  have ⟨_, hkl2⟩ := klDiv_smLaw_gam μ₂ hB_pos one_pos hm₂
  set d₁ := (klDiv T₁ (gam n B)).toReal / (n : ℝ)
  set d₂ := (klDiv T₂ (gam n B)).toReal / (n : ℝ)
  set Δ₁ := P - secMom μ₁ / (n : ℝ)
  set Δ₂ := P - secMom μ₂ / (n : ℝ)
  have hΔ₁_nn : 0 ≤ Δ₁ := by
    have : secMom μ₁ / (n : ℝ) ≤ P := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have hΔ₂_nn : 0 ≤ Δ₂ := by
    have : secMom μ₂ / (n : ℝ) ≤ P := (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have hδ₁_eq : δ₁ = d₁ + Δ₁ / (2 * B) := by
    dsimp only [δ₁, d₁, Δ₁, T₁]
    rw [hkl1, secMom_smLaw μ₁ one_pos hm₁, mul_one]
    field_simp [hn_pos.ne', hB_pos.ne']; ring
  have hδ₂_eq : δ₂ = d₂ + Δ₂ / (2 * B) := by
    dsimp only [δ₂, d₂, Δ₂, T₂]
    rw [hkl2, secMom_smLaw μ₂ one_pos hm₂, mul_one]
    field_simp [hn_pos.ne', hB_pos.ne']; ring
  let ξu : Measure (V n) := if u = 0 then Measure.dirac 0 else gam n u
  haveI : IsProbabilityMeasure ξu := by dsimp only [ξu]; split_ifs <;> infer_instance
  let μX := convM (scaleM a μ₁) ξu
  haveI : IsProbabilityMeasure μX := isProb_convM (scaleM a μ₁) ξu
  let μA := convM μX (scaleM b T₂)
  haveI : IsProbabilityMeasure μA := isProb_convM μX (scaleM b T₂)
  haveI := isProb_convM (scaleM a μ₁) (scaleM b μ₂)
  have hsmA_eq : smLaw μA v = smLaw (convM (scaleM a μ₁) (scaleM b μ₂)) s2 := by
    have hs2_split : u + b ^ 2 + v = s2 := by dsimp only [v, rσ, rSigma]; ring
    have hscale_sm : scaleM b T₂ = convM (scaleM b μ₂) (gam n (b ^ 2)) := by
      unfold T₂; rw [smLaw_eq_map μ₂ one_pos]
      change scaleM b (convM μ₂ (gam n 1)) = convM (scaleM b μ₂) (gam n (b ^ 2))
      rw [scaleM_convM, scaleM_gam b one_pos, mul_one]
    have hξ_gam : convM (convM ξu (gam n (b ^ 2))) (gam n v) = gam n s2 := by
      rw [convM_assoc, convM_gam (sq_pos_of_pos hb_pos) hv_pos]
      dsimp only [ξu]
      split_ifs with hu0
      · rw [dirac_zero_convM, show b ^ 2 + v = s2 by linarith]
      · have hu_pos : 0 < u := lt_of_le_of_ne hfeas.u_nonneg (Ne.symm hu0)
        rw [convM_gam hu_pos (by positivity), show u + (b ^ 2 + v) = s2 by linarith]
    haveI := isProb_convM ξu (gam n (b ^ 2))
    haveI := isProb_convM (scaleM b μ₂) (gam n (b ^ 2))
    haveI := isProb_convM (scaleM b μ₂) (convM ξu (gam n (b ^ 2)))
    rw [smLaw_eq_map μA hv_pos, smLaw_eq_map (convM (scaleM a μ₁) (scaleM b μ₂)) hs2_pos]
    change convM μA (gam n v) = convM (convM (scaleM a μ₁) (scaleM b μ₂)) (gam n s2)
    unfold μA μX
    rw [hscale_sm, convM_assoc (scaleM a μ₁) ξu _,
      ← convM_assoc ξu (scaleM b μ₂) (gam n (b ^ 2)),
      convM_comm ξu (scaleM b μ₂), convM_assoc (scaleM b μ₂) ξu (gam n (b ^ 2)),
      ← convM_assoc (scaleM a μ₁) (scaleM b μ₂) (convM ξu (gam n (b ^ 2))),
      convM_assoc (convM (scaleM a μ₁) (scaleM b μ₂)) (convM ξu (gam n (b ^ 2))) (gam n v),
      hξ_gam]
  have hKL_bound : (klDiv (smLaw (convM (scaleM a μ₁) (scaleM b μ₂)) s2) (gam n Vσ)).toReal / (n : ℝ) ≤
      α * d₁ + ((a ^ 2 - u) / v) * d₂ := by
    rw [← hsmA_eq]
    rcases hfeas.s2p_le_B.eq_or_lt with hs₂_eq | hs₂_lt
    · exact lemma_3_KL_eq hT2 hK hn ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩ μ₁ μ₂ hm₁ hm₂
        (by have := (div_eq_iff (sq_pos_of_pos hb_pos).ne').mp hs₂_eq; dsimp only [a, b, B, u] at this; linarith)
    · exact lemma_3_KL_lt hEPI hT2 hK hn ⟨hP, ht0, ht1, hs1, hs_ub, ha2_lt⟩ μ₁ μ₂ hm₁ hm₂ hc₂ hs₂_lt
  have hm_ab : HasFinSecMom (convM (scaleM a μ₁) (scaleM b μ₂)) :=
    hasFinSecMom_convM _ _ (hasFinSecMom_scaleM μ₁ a hm₁) (hasFinSecMom_scaleM μ₂ b hm₂)
  have hkl_final := (klDiv_smLaw_gam (convM (scaleM a μ₁) (scaleM b μ₂)) hVσ_pos hs2_pos hm_ab).2
  have hsec_ab : secMom (convM (scaleM a μ₁) (scaleM b μ₂)) = a ^ 2 * secMom μ₁ + b ^ 2 * secMom μ₂ := by
    rw [secMom_convM_zero_mean _ _ (hasFinSecMom_scaleM μ₁ a hm₁) (hasFinSecMom_scaleM μ₂ b hm₂)
      (meanVec_scaleM b μ₂ hc₂), secMom_scaleM, secMom_scaleM]
  rw [hkl_final, secMom_smLaw _ hs2_pos hm_ab, hsec_ab] at hKL_bound
  have hpow_diff : ((n : ℝ) * Vσ - (a ^ 2 * secMom μ₁ + b ^ 2 * secMom μ₂ + (n : ℝ) * s2)) / (2 * Vσ) / (n : ℝ) =
      a ^ 2 / (2 * Vσ) * Δ₁ + b ^ 2 / (2 * Vσ) * Δ₂ := by
    dsimp only [Vσ, VSigma, Δ₁, Δ₂, a, b]
    field_simp [hn_pos.ne', hVσ_pos.ne']; ring
  have h1 : a ^ 2 / (2 * Vσ) * Δ₁ ≤ α * (Δ₁ / (2 * B)) := by
    have h := mul_le_mul_of_nonneg_right hfeas.a2_coeff_lt.le hΔ₁_nn
    dsimp only [a, B, Vσ, α] at *
    linarith [show alphaParam P t / (2 * (1 + P)) * Δ₁ = alphaParam P t * (Δ₁ / (2 * (1 + P))) by ring]
  have h2 : b ^ 2 / (2 * Vσ) * Δ₂ ≤ ((a ^ 2 - u) / v) * (Δ₂ / (2 * B)) := by
    have h := mul_le_mul_of_nonneg_right hfeas.b2_coeff_lt.le hΔ₂_nn
    dsimp only [a, b, B, Vσ, u, rσ, v] at *
    linarith [show ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) / (2 * (1 + P)) * Δ₂ =
      ((1 + t) ^ 2 - uParam P t) / (rSigma t s2 - uParam P t) * (Δ₂ / (2 * (1 + P))) by ring]
  rw [hδ₁_eq, hδ₂_eq]
  have hsplit : (gaussEnt n Vσ - diffEnt (convM (scaleM a μ₁) (scaleM b μ₂)) s2 -
      ((n : ℝ) * Vσ - (a ^ 2 * secMom μ₁ + b ^ 2 * secMom μ₂ + (n : ℝ) * s2)) / (2 * Vσ)) / (n : ℝ) =
      (gaussEnt n Vσ - diffEnt (convM (scaleM a μ₁) (scaleM b μ₂)) s2) / (n : ℝ) -
        ((n : ℝ) * Vσ - (a ^ 2 * secMom μ₁ + b ^ 2 * secMom μ₂ + (n : ℝ) * s2)) / (2 * Vσ) / (n : ℝ) := by
    ring
  rw [hsplit, hpow_diff] at hKL_bound
  linarith

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
