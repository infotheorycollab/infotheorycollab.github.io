import InfoTheory.PaperProofs.ComputeAndForwardMacBoundsSupport.StructuralLemmas
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Gaussian Transport & KL-Smoothing Helpers (for Lemma 3)

Proves genuinely from `TwoWayRelayStrictConverse.GaussianT2` and Mathlib's
`InformationTheory.klDiv` (`klDiv_map_le`, `klDiv_compProd_eq_add`, `klDiv_compProd_left`):
- `gamShift n ℓ v`: shifted isotropic Gaussian `N(ℓ, v I_n)` and `gaussKernel n c v`.
- `klDiv_gamShift_gamShift`: `D(N(x, v I_n) ‖ N(y, v I_n)) = ‖x - y‖² / (2v)`.
- `W2Sq_le_of_GaussianT2`: shifted/scaled Talagrand `T₂` inequality
  `W₂²(ν, N(ℓ, s I_n)) ≤ 2 s D(ν ‖ N(ℓ, s I_n))`, deduced directly from standard `GaussianT2`.
- `klDiv_compProd_gaussKernel_le`: for any coupling `cpl` of `(μA, μA*)`,
  `D(A + √v Z ‖ G_{V₀ + v}) ≤ D(A* ‖ G_{V₀}) + E_π[‖A - A*‖²] / (2v)` (Lemma 3 Step 4).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

variable {n : ℕ}

/-! ### Shifted Isotropic Gaussian `N(ℓ, v I_n)` and Markov Kernel -/

/-- The shifted isotropic Gaussian measure `N(ℓ, v I_n)` on `ℝⁿ`. -/
noncomputable def gamShift (n : ℕ) (ℓ : V n) (v : ℝ) : Measure (V n) :=
  (gam n v).map (fun z => ℓ + z)

lemma isProb_gamShift (ℓ : V n) (v : ℝ) : IsProbabilityMeasure (gamShift n ℓ v) := ⟨by
  unfold gamShift; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp⟩

lemma gamShift_zero (v : ℝ) : gamShift n (0 : V n) v = gam n v := by
  unfold gamShift; simp [Measure.map_id]

lemma gamShift_eq_withDensity (ℓ : V n) {v : ℝ} (hv : 0 < v) :
    gamShift n ℓ v = volume.withDensity fun y => ENNReal.ofReal (gd v (y - ℓ)) := by
  refine Measure.ext fun s hs => ?_
  unfold gamShift
  have htr : Measurable (fun z : V n => ℓ + z) := by fun_prop
  rw [Measure.map_apply htr hs, ← lintegral_indicator_one (htr hs)]
  have h1 := lintegral_gam_shift hv (h := s.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hs) ℓ
  have h2 : ∫⁻ z, ((fun z => ℓ + z) ⁻¹' s).indicator (1 : V n → ℝ≥0∞) z ∂(gam n v) =
      ∫⁻ z, s.indicator (fun _ => (1 : ℝ≥0∞)) (ℓ + z) ∂(gam n v) := by
    refine lintegral_congr fun z => ?_
    by_cases hz : ℓ + z ∈ s <;> simp [Set.indicator, hz]
  rw [h2, h1, withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s <;> simp [Set.indicator, hy]

/-- Gaussian Markov kernel `x ↦ N(c • x, v I_n)`. -/
noncomputable def gaussKernel (n : ℕ) (c v : ℝ) : Kernel (V n) (V n) where
  toFun x := gamShift n (c • x) v
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun x : V n => gamShift n (c • x) v s) =
        fun x => ∫⁻ z : V n, s.indicator (fun _ => (1 : ℝ≥0∞)) (c • x + z) ∂(gam n v) := by
      funext x
      unfold gamShift
      have htr : Measurable (fun z : V n => c • x + z) := by fun_prop
      rw [Measure.map_apply htr hs, ← lintegral_indicator_one (htr hs)]
      refine lintegral_congr fun z => ?_
      by_cases hz : c • x + z ∈ s <;> simp [Set.indicator, hz]
    rw [heq]
    have hm : Measurable fun p : V n × V n => s.indicator (fun _ => (1 : ℝ≥0∞)) (c • p.1 + p.2) :=
      (measurable_const.indicator hs).comp ((measurable_fst.const_smul c).add measurable_snd)
    exact hm.lintegral_prod_right'

instance isMarkov_gaussKernel (n : ℕ) (c v : ℝ) : IsMarkovKernel (gaussKernel n c v) :=
  ⟨fun x => isProb_gamShift (c • x) v⟩

lemma gaussKernel_apply (c v : ℝ) (x : V n) : gaussKernel n c v x = gamShift n (c • x) v := rfl

lemma compProd_map_snd_gaussKernel (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    (μ ⊗ₘ gaussKernel n 1 v).map Prod.snd = smLaw μ v := by
  refine Measure.ext fun s hs => ?_
  have hind : Measurable (s.indicator (1 : V n → ℝ≥0∞)) := measurable_const.indicator hs
  rw [Measure.map_apply measurable_snd hs, Measure.compProd_apply (measurable_snd hs),
    ← lintegral_indicator_one hs, lintegral_smLaw μ hv hind]
  refine lintegral_congr fun x => ?_
  have htr : Measurable (fun z : V n => x + z) := by fun_prop
  have hpre : Prod.mk x ⁻¹' (Prod.snd ⁻¹' s) = s := rfl
  rw [gaussKernel_apply, one_smul, gamShift, hpre, Measure.map_apply htr hs,
    ← lintegral_indicator_one (htr hs)]
  refine lintegral_congr fun z => ?_
  by_cases hz : x + z ∈ s <;> simp [Set.indicator, hz]

/-! ### Shifted and Scaled Gaussian Talagrand `T₂` Inequality -/

/-- **Shifted and scaled Gaussian Talagrand `T₂` inequality**:
deduced directly from `TwoWayRelayStrictConverse.GaussianT2` by affine bijection
`x ↦ (√s)⁻¹ • (x - ℓ)`. -/
theorem W2Sq_le_of_GaussianT2 (hT2 : GaussianT2) {s : ℝ} (hs : 0 < s) (ℓ : V n)
    (ν : Measure (V n)) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (gamShift n ℓ s) ≠ ⊤) :
    W2Sq ν (gamShift n ℓ s) ≤ ENNReal.ofReal (2 * s) * klDiv ν (gamShift n ℓ s) := by
  set rt := √s
  have hrt : 0 < rt := Real.sqrt_pos.mpr hs
  have hrt_sq : rt ^ 2 = s := Real.sq_sqrt hs.le
  let fwd : V n → V n := fun x => rt⁻¹ • (x - ℓ)
  let bwd : V n → V n := fun u => ℓ + rt • u
  have hfwd_m : Measurable fwd := (measurable_id.sub measurable_const).const_smul rt⁻¹
  have hbwd_m : Measurable bwd := measurable_const.add (measurable_id.const_smul rt)
  have hfb : ∀ u, fwd (bwd u) = u := fun u => by
    dsimp only [fwd, bwd]; rw [add_sub_cancel_left, inv_smul_smul₀ hrt.ne']
  have hbf : ∀ x, bwd (fwd x) = x := fun x => by
    dsimp only [fwd, bwd]; rw [smul_inv_smul₀ hrt.ne', add_sub_cancel]
  -- fwd maps gamShift n ℓ s to gam n 1
  have hmap_gam : (gamShift n ℓ s).map fwd = gam n 1 := by
    unfold gamShift
    rw [Measure.map_map hfwd_m (by fun_prop)]
    have hcomp : (fwd ∘ fun z => ℓ + z) = fun z => rt⁻¹ • z := by
      funext z; simp [fwd]
    rw [hcomp]
    unfold gam
    refine (Measure.pi_eq fun t ht => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi ht)]
    have hpre : (fun z : V n => rt⁻¹ • z) ⁻¹' Set.univ.pi t =
        Set.univ.pi fun i => (fun a : ℝ => rt⁻¹ * a) ⁻¹' t i := by ext z; simp
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1d : (gaussianReal 0 s.toNNReal).map (fun a => rt⁻¹ * a) = gaussianReal 0 (1 : ℝ).toNNReal := by
      have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := s.toNNReal) rt⁻¹
      have hv : (rt⁻¹) ^ 2 * s = 1 := by rw [inv_pow, hrt_sq]; exact inv_mul_cancel₀ hs.ne'
      rw [h]; congr 1
      · simp
      · ext; simp [Real.coe_toNNReal _ hs.le, hrt_sq, hs.ne']
    rw [← h1d, Measure.map_apply (by fun_prop) (ht i)]
  let ν' := ν.map fwd
  have : IsProbabilityMeasure ν' := ⟨by rw [Measure.map_apply hfwd_m MeasurableSet.univ]; simp⟩
  have := isProb_gamShift ℓ s
  have hkl_le : klDiv ν' (gam n 1) ≤ klDiv ν (gamShift n ℓ s) := by
    rw [← hmap_gam]
    exact klDiv_map_le ν (gamShift n ℓ s) hfwd_m
  have hfin' : klDiv ν' (gam n 1) ≠ ⊤ := ne_top_of_le_ne_top hfin hkl_le
  obtain ⟨q, hq1, hq2, hq3⟩ := hT2 n ν' inferInstance hfin'
  -- Push q forward by (bwd, bwd) to get a coupling of (ν, gamShift n ℓ s)
  let cpl := q.map (Prod.map bwd bwd)
  have hπ1 : cpl.map Prod.fst = ν := by
    unfold cpl
    rw [Measure.map_map measurable_fst (hbwd_m.prodMap hbwd_m)]
    have : Prod.fst ∘ Prod.map bwd bwd = bwd ∘ Prod.fst := rfl
    rw [this, ← Measure.map_map hbwd_m measurable_fst, hq1, Measure.map_map hbwd_m hfwd_m]
    simp [Function.comp_def, hbf, Measure.map_id]
  have hπ2 : cpl.map Prod.snd = gamShift n ℓ s := by
    unfold cpl
    rw [Measure.map_map measurable_snd (hbwd_m.prodMap hbwd_m)]
    have : Prod.snd ∘ Prod.map bwd bwd = bwd ∘ Prod.snd := rfl
    rw [this, ← Measure.map_map hbwd_m measurable_snd, hq2, ← hmap_gam, Measure.map_map hbwd_m hfwd_m]
    simp [Function.comp_def, hbf, Measure.map_id]
  have hcost : ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂cpl =
      ENNReal.ofReal s * ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q := by
    unfold cpl
    have hnsq_m : Measurable fun p : V n × V n => ENNReal.ofReal (nsq (p.1 - p.2)) :=
      (measurable_nsq.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
    rw [lintegral_map hnsq_m (hbwd_m.prodMap hbwd_m), ← lintegral_const_mul _ hnsq_m]
    refine lintegral_congr fun p => ?_
    have hsub : bwd p.1 - bwd p.2 = rt • (p.1 - p.2) := by
      dsimp only [bwd]; rw [smul_sub]; abel
    dsimp only [Prod.map]
    rw [hsub, nsq_smul, hrt_sq, ENNReal.ofReal_mul hs.le]
  calc W2Sq ν (gamShift n ℓ s)
      ≤ ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂cpl :=
        csInf_le ⟨0, fun _ _ => zero_le⟩ ⟨cpl, hπ1, hπ2, rfl⟩
    _ = ENNReal.ofReal s * ∫⁻ p, ENNReal.ofReal (nsq (p.1 - p.2)) ∂q := hcost
    _ ≤ ENNReal.ofReal s * (2 * klDiv ν' (gam n 1)) := by gcongr
    _ ≤ ENNReal.ofReal s * (2 * klDiv ν (gamShift n ℓ s)) := by gcongr
    _ = ENNReal.ofReal (2 * s) * klDiv ν (gamShift n ℓ s) := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]; ring

/-! ### Step 4: Gaussian Smoothing KL Bound via `klDiv_map_le` and `klDiv_compProd_eq_add` -/

/-- Exact KL divergence between two coupled Gaussian kernels `cpl ⊗ₘ N(p.1, v I_n)` and
`cpl ⊗ₘ N(p.2, v I_n)`: equals `E_π[‖p.1 - p.2‖²] / (2v)`. -/
lemma klDiv_compProd_gauss_shift {v : ℝ} (hv : 0 < v) (cpl : Measure (V n × V n))
    [IsProbabilityMeasure cpl]
    (hfin : Integrable (fun p : V n × V n => nsq (p.1 - p.2)) cpl) :
    let κ₁ : Kernel (V n × V n) (V n) := (gaussKernel n 1 v).comap Prod.fst measurable_fst
    let κ₂ : Kernel (V n × V n) (V n) := (gaussKernel n 1 v).comap Prod.snd measurable_snd
    klDiv (cpl ⊗ₘ κ₁) (cpl ⊗ₘ κ₂) =
      ENNReal.ofReal ((∫ p, nsq (p.1 - p.2) ∂cpl) / (2 * v)) := by
  intro κ₁ κ₂
  -- Both measures are absolutely continuous w.r.t. cpl.prod volume with explicit densities gd v (y - p.i)
  have hdens : ∀ (κ : Kernel (V n × V n) (V n)) [IsSFiniteKernel κ] (proj : V n × V n → V n),
      (∀ p, κ p = gamShift n (proj p) v) → Measurable proj →
      cpl ⊗ₘ κ = (cpl.prod volume).withDensity (fun q => ENNReal.ofReal (gd v (q.2 - proj q.1))) := by
    intro κ _ proj hκ hpm
    refine Measure.ext fun s hs => ?_
    have hgd_m : Measurable (s.indicator fun q : (V n × V n) × V n => ENNReal.ofReal (gd v (q.2 - proj q.1))) :=
      ((measurable_gd v).comp (measurable_snd.sub (hpm.comp measurable_fst))).ennreal_ofReal.indicator hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ hgd_m.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [hκ p, gamShift_eq_withDensity (proj p) hv, withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    refine lintegral_congr fun y => ?_
    by_cases hy : (p, y) ∈ s <;> simp [Set.indicator, hy]
  have hP := hdens κ₁ Prod.fst (fun p => by simp [κ₁, gaussKernel_apply]) measurable_fst
  have hQ := hdens κ₂ Prod.snd (fun p => by simp [κ₂, gaussKernel_apply]) measurable_snd
  have hac : cpl ⊗ₘ κ₁ ≪ cpl ⊗ₘ κ₂ := by
    rw [hP, hQ]
    refine Measure.AbsolutelyContinuous.trans (withDensity_absolutelyContinuous _ _) ?_
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff (by fun_prop)] at h0
    have hae : ∀ᵐ q ∂((cpl.prod volume).restrict s), False := h0.mono fun q hq =>
      (ENNReal.ofReal_pos.mpr (gd_pos hv _)).ne' hq
    simpa [ae_iff, Measure.restrict_apply_univ] using hae
  have hrn : (cpl ⊗ₘ κ₁).rnDeriv (cpl ⊗ₘ κ₂) =ᵐ[cpl ⊗ₘ κ₁]
      fun q => ENNReal.ofReal (gd v (q.2 - q.1.1) / gd v (q.2 - q.1.2)) := by
    have h1 : (cpl ⊗ₘ κ₁).rnDeriv (cpl.prod volume) =ᵐ[cpl.prod volume]
        fun q => ENNReal.ofReal (gd v (q.2 - q.1.1)) := by
      rw [hP]; exact Measure.rnDeriv_withDensity (cpl.prod volume) (by fun_prop)
    have h2 : (cpl ⊗ₘ κ₂).rnDeriv (cpl.prod volume) =ᵐ[cpl.prod volume]
        fun q => ENNReal.ofReal (gd v (q.2 - q.1.2)) := by
      rw [hQ]; exact Measure.rnDeriv_withDensity (cpl.prod volume) (by fun_prop)
    have h3 : (cpl ⊗ₘ κ₁).rnDeriv (cpl ⊗ₘ κ₂) * (cpl ⊗ₘ κ₂).rnDeriv (cpl.prod volume) =ᵐ[cpl.prod volume]
        (cpl ⊗ₘ κ₁).rnDeriv (cpl.prod volume) :=
      Measure.rnDeriv_mul_rnDeriv hac
    have hac_pv : cpl ⊗ₘ κ₁ ≪ cpl.prod volume := by rw [hP]; exact withDensity_absolutelyContinuous _ _
    filter_upwards [hac_pv.ae_le h1, hac_pv.ae_le h2, hac_pv.ae_le h3] with q hq1 hq2 hq3
    simp only [Pi.mul_apply] at hq3
    rw [hq1, hq2] at hq3
    rw [ENNReal.ofReal_div_of_pos (gd_pos hv _)]
    exact (ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr (gd_pos hv _)).ne' ENNReal.ofReal_ne_top).mpr
      (by rw [mul_comm]; exact hq3)
  have hllr : llr (cpl ⊗ₘ κ₁) (cpl ⊗ₘ κ₂) =ᵐ[cpl ⊗ₘ κ₁]
      fun q => (nsq (q.2 - q.1.2) - nsq (q.2 - q.1.1)) / (2 * v) := by
    filter_upwards [hrn] with q hq
    unfold llr
    rw [hq, ENNReal.toReal_ofReal (div_nonneg (gd_pos hv _).le (gd_pos hv _).le),
      Real.log_div (gd_pos hv _).ne' (gd_pos hv _).ne', log_gd hv, log_gd hv]
    ring
  -- Express cpl ⊗ₘ κ₁ as pushforward of cpl.prod (gam n v) by (p, z) ↦ (p, p.1 + z)
  have hmapP : (cpl.prod (gam n v)).map (fun r : (V n × V n) × V n => (r.1, r.1.1 + r.2)) = cpl ⊗ₘ κ₁ := by
    refine Measure.ext fun s hs => ?_
    let fadd : (V n × V n) × V n → (V n × V n) × V n := fun r => (r.1, r.1.1 + r.2)
    have hfadd : Measurable fadd := by fun_prop
    have hind_f : Measurable ((fadd ⁻¹' s).indicator (1 : (V n × V n) × V n → ℝ≥0∞)) :=
      measurable_const.indicator (hfadd hs)
    rw [Measure.map_apply hfadd hs, Measure.compProd_apply hs,
      ← lintegral_indicator_one (hfadd hs), lintegral_prod _ hind_f.aemeasurable]
    refine lintegral_congr fun p => ?_
    have htr : Measurable (fun z : V n => p.1 + z) := by fun_prop
    simp only [κ₁, Kernel.comap_apply, gaussKernel_apply, one_smul, gamShift,
      Measure.map_apply htr (measurable_prodMk_left hs),
      ← lintegral_indicator_one (htr (measurable_prodMk_left hs))]
    refine lintegral_congr fun z => ?_
    by_cases hz : (p, p.1 + z) ∈ s <;> simp [Set.indicator, fadd, hz]
  -- Under (p, z), (nsq (p.1 + z - p.2) - nsq z) / (2v) = (nsq (p.1 - p.2) + 2 dot (p.1 - p.2) z) / (2v)
  have hdot_m : Measurable fun r : (V n × V n) × V n => 2 * dot (r.1.1 - r.1.2) r.2 := by
    unfold dot; fun_prop
  have hint_z : Integrable (fun r : (V n × V n) × V n =>
      (nsq (r.1.1 + r.2 - r.1.2) - nsq (r.1.1 + r.2 - r.1.1)) / (2 * v)) (cpl.prod (gam n v)) := by
    have hrew : (fun r : (V n × V n) × V n =>
        (nsq (r.1.1 + r.2 - r.1.2) - nsq (r.1.1 + r.2 - r.1.1)) / (2 * v)) =
        fun r => (nsq (r.1.1 - r.1.2) + 2 * dot (r.1.1 - r.1.2) r.2) / (2 * v) := by
      funext r
      have h1 : r.1.1 + r.2 - r.1.2 = (r.1.1 - r.1.2) + r.2 := by abel
      have h2 : r.1.1 + r.2 - r.1.1 = r.2 := by abel
      rw [h1, h2, nsq_add]; ring
    rw [hrew]
    have h1 : Integrable (fun r : (V n × V n) × V n => nsq (r.1.1 - r.1.2)) (cpl.prod (gam n v)) :=
      hfin.comp_fst (gam n v)
    have h2 : Integrable (fun r : (V n × V n) × V n => nsq r.2) (cpl.prod (gam n v)) :=
      integrable_nsq_gam.comp_snd cpl
    have hdot : Integrable (fun r : (V n × V n) × V n => 2 * dot (r.1.1 - r.1.2) r.2) (cpl.prod (gam n v)) := by
      refine (h1.add h2).mono' hdot_m.aestronglyMeasurable (ae_of_all _ fun r => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
      simp only [Pi.add_apply]
      linarith [abs_dot_le (r.1.1 - r.1.2) r.2]
    exact (h1.add hdot).div_const (2 * v)
  have hint_llr : Integrable (llr (cpl ⊗ₘ κ₁) (cpl ⊗ₘ κ₂)) (cpl ⊗ₘ κ₁) := by
    rw [integrable_congr hllr, ← hmapP]
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mpr hint_z
  have hval : ∫ q, llr (cpl ⊗ₘ κ₁) (cpl ⊗ₘ κ₂) q ∂(cpl ⊗ₘ κ₁) = (∫ p, nsq (p.1 - p.2) ∂cpl) / (2 * v) := by
    rw [integral_congr_ae hllr, ← hmapP, integral_map (by fun_prop) (by fun_prop)]
    have hrew : (fun r : (V n × V n) × V n =>
        (nsq (r.1.1 + r.2 - r.1.2) - nsq (r.1.1 + r.2 - r.1.1)) / (2 * v)) =
        fun r => (nsq (r.1.1 - r.1.2) + 2 * dot (r.1.1 - r.1.2) r.2) / (2 * v) := by
      funext r
      have h1 : r.1.1 + r.2 - r.1.2 = (r.1.1 - r.1.2) + r.2 := by abel
      have h2 : r.1.1 + r.2 - r.1.1 = r.2 := by abel
      rw [h1, h2, nsq_add]; ring
    rw [hrew, integral_div, integral_prod _ (by
      have h1 : Integrable (fun r : (V n × V n) × V n => nsq (r.1.1 - r.1.2)) (cpl.prod (gam n v)) :=
        hfin.comp_fst (gam n v)
      have h2 : Integrable (fun r : (V n × V n) × V n => nsq r.2) (cpl.prod (gam n v)) :=
        integrable_nsq_gam.comp_snd cpl
      have hdot : Integrable (fun r : (V n × V n) × V n => 2 * dot (r.1.1 - r.1.2) r.2) (cpl.prod (gam n v)) := by
        refine (h1.add h2).mono' hdot_m.aestronglyMeasurable (ae_of_all _ fun r => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]; simp only [Pi.add_apply]
        linarith [abs_dot_le (r.1.1 - r.1.2) r.2]
      exact h1.add hdot)]
    congr 1
    have hinner : ∀ p : V n × V n, ∫ z : V n, (nsq (p.1 - p.2) + 2 * dot (p.1 - p.2) z) ∂(gam n v) =
        nsq (p.1 - p.2) := fun p => by
      have hdot_i : Integrable (fun z : V n => 2 * dot (p.1 - p.2) z) (gam n v) := by
        have hdm : Measurable fun z : V n => 2 * dot (p.1 - p.2) z := by unfold dot; fun_prop
        refine ((integrable_const (nsq (p.1 - p.2))).add integrable_nsq_gam).mono' hdm.aestronglyMeasurable
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]; simp only [Pi.add_apply]
        linarith [abs_dot_le (p.1 - p.2) z]
      rw [integral_add (integrable_const _) hdot_i]
      have hdot0 : ∫ z : V n, 2 * dot (p.1 - p.2) z ∂(gam n v) = 0 := by
        rw [integral_const_mul]; unfold dot
        rw [integral_finsetSum _ fun i _ => ?_]
        · simp [integral_const_mul, integral_coord_gam_zero]
        · refine ((integrable_const (1 : ℝ)).add (Bridge.integrable_sq_coord_awgnNoise v i)).const_mul
            (|(p.1 - p.2) i|) |>.mono' ((measurable_const.mul (measurable_pi_apply i)).aestronglyMeasurable)
            (ae_of_all _ fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have : |z i| ≤ 1 + (z i) ^ 2 := by nlinarith [sq_nonneg (|z i| - 1), sq_abs (z i)]
          exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      simp [hdot0]
    simp_rw [hinner]
  rw [klDiv_of_ac_of_integrable hac hint_llr]
  simp only [probReal_univ, hval, add_sub_cancel_right]

/-- **Lemma 3 Step 4 (Gaussian smoothing inequality)**:
For any probability coupling `cpl` of `(μA, μA*)` with finite second moments, `V0 > 0`, `v > 0`:
`D(smLaw μA v ‖ G_{V₀ + v}) ≤ D(μA* ‖ G_{V₀}) + E_π[‖A - A*‖²] / (2v)`. -/
theorem klDiv_gaussian_smoothing_le {V0 v : ℝ} (hV0 : 0 < V0) (hv : 0 < v)
    (μA μAStar : Measure (V n)) [IsProbabilityMeasure μA] [IsProbabilityMeasure μAStar]
    (cpl : Measure (V n × V n)) [IsProbabilityMeasure cpl]
    (hπ1 : cpl.map Prod.fst = μA) (hπ2 : cpl.map Prod.snd = μAStar)
    (hfin : Integrable (fun p : V n × V n => nsq (p.1 - p.2)) cpl) :
    klDiv (smLaw μA v) (gam n (V0 + v)) ≤
      klDiv μAStar (gam n V0) + ENNReal.ofReal ((∫ p, nsq (p.1 - p.2) ∂cpl) / (2 * v)) := by
  let κ : Kernel (V n) (V n) := gaussKernel n 1 v
  let κ₁ : Kernel (V n × V n) (V n) := κ.comap Prod.fst measurable_fst
  let κ₂ : Kernel (V n × V n) (V n) := κ.comap Prod.snd measurable_snd
  -- Project (a, a*, y) ↦ (a*, y)
  let proj : (V n × V n) × V n → V n × V n := fun q => (q.1.2, q.2)
  have hproj_m : Measurable proj := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let P_pair : Measure (V n × V n) := (cpl ⊗ₘ κ₁).map proj
  have hQ_pair : (cpl ⊗ₘ κ₂).map proj = μAStar ⊗ₘ κ := by
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hproj_m hs, Measure.compProd_apply (hproj_m hs),
      Measure.compProd_apply hs, ← hπ2,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    rfl
  have hP_fst : P_pair.map Prod.fst = μAStar := by
    unfold P_pair
    rw [Measure.map_map measurable_fst hproj_m]
    have hcomp : Prod.fst ∘ proj = Prod.snd ∘ Prod.fst := rfl
    have hfst : (cpl ⊗ₘ κ₁).map Prod.fst = cpl := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (measurable_fst hs)]
      have h1 : ∀ p : V n × V n, κ₁ p (Prod.mk p ⁻¹' (Prod.fst ⁻¹' s)) =
          s.indicator (1 : V n × V n → ℝ≥0∞) p := fun p => by
        by_cases hp : p ∈ s
        · have hpre : (Prod.mk p ⁻¹' (Prod.fst ⁻¹' s) : Set (V n)) = Set.univ := by ext z; simp [hp]
          rw [hpre, Set.indicator_of_mem hp, Pi.one_apply, measure_univ]
        · have hpre : (Prod.mk p ⁻¹' (Prod.fst ⁻¹' s) : Set (V n)) = ∅ := by ext z; simp [hp]
          rw [hpre, Set.indicator_of_notMem hp, measure_empty]
      simp_rw [h1]
      exact lintegral_indicator_one hs
    rw [hcomp, ← Measure.map_map measurable_snd measurable_fst, hfst, hπ2]
  have hP_snd : P_pair.map Prod.snd = smLaw μA v := by
    unfold P_pair
    rw [Measure.map_map measurable_snd hproj_m]
    have hcomp : Prod.snd ∘ proj = Prod.snd := rfl
    rw [hcomp, ← compProd_map_snd_gaussKernel μA hv]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply measurable_snd hs, Measure.map_apply measurable_snd hs,
      Measure.compProd_apply (measurable_snd hs), Measure.compProd_apply (measurable_snd hs),
      ← hπ1, lintegral_map (Kernel.measurable_kernel_prodMk_left (measurable_snd hs)) measurable_fst]
    rfl
  have hgam_snd : ((gam n V0) ⊗ₘ κ).map Prod.snd = gam n (V0 + v) := by
    rw [compProd_map_snd_gaussKernel (gam n V0) hv, smLaw_eq_map (gam n V0) hv]
    exact convM_gam hV0 hv
  haveI : IsProbabilityMeasure P_pair :=
    ⟨by unfold P_pair; rw [Measure.map_apply hproj_m MeasurableSet.univ]; simp⟩
  let η : Kernel (V n) (V n) := condDistrib Prod.snd Prod.fst P_pair
  have hdisint : μAStar ⊗ₘ η = P_pair := by
    have h := compProd_map_condDistrib (μ := P_pair) measurable_fst.aemeasurable measurable_snd.aemeasurable
    rw [hP_fst] at h
    simpa [η, Measure.map_id] using h
  calc klDiv (smLaw μA v) (gam n (V0 + v))
      = klDiv (P_pair.map Prod.snd) (((gam n V0) ⊗ₘ κ).map Prod.snd) := by rw [hP_snd, hgam_snd]
    _ ≤ klDiv P_pair ((gam n V0) ⊗ₘ κ) := klDiv_map_le _ _ measurable_snd
    _ = klDiv (μAStar ⊗ₘ η) ((gam n V0) ⊗ₘ κ) := by rw [hdisint]
    _ = klDiv μAStar (gam n V0) + klDiv (μAStar ⊗ₘ η) (μAStar ⊗ₘ κ) :=
        klDiv_compProd_eq_add μAStar (gam n V0) η κ
    _ = klDiv μAStar (gam n V0) + klDiv ((cpl ⊗ₘ κ₁).map proj) ((cpl ⊗ₘ κ₂).map proj) := by
        rw [hdisint, hQ_pair]
    _ ≤ klDiv μAStar (gam n V0) + klDiv (cpl ⊗ₘ κ₁) (cpl ⊗ₘ κ₂) :=
        add_le_add_right (klDiv_map_le _ _ hproj_m) _
    _ = klDiv μAStar (gam n V0) + ENNReal.ofReal ((∫ p, nsq (p.1 - p.2) ∂cpl) / (2 * v)) := by
        rw [klDiv_compProd_gauss_shift hv cpl hfin]

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
