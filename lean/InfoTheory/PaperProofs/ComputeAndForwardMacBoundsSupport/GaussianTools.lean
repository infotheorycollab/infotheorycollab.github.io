import InfoTheory.PaperProofs.TwoWayRelayStrictConverseSupport.Gauss
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Convex.Integral

/-!
# Gaussian-Smoothed Densities, Differential Entropy, and Midpoint Convexity

Core $n$-dimensional Gaussian-smoothing tools for `compute-and-forward-mac-bounds`, built on top
of `TwoWayRelayStrictConverseSupport.Gauss` (`V n`, `nsq`, `dot`, `gd`, `gam`, `lz`) and Mathlib's
`InformationTheory.klDiv`:

- `smPdf μ v`, `smLaw μ v`: density and law of `X + √v Z` for `X ~ μ` and independent `Z ~ N(0, I_n)`.
- `diffEnt μ v`, `entPower n μ v`, `gaussEnt n v`: differential entropy and entropy power.
- `diffEnt_le_crossEnt`: Gibbs' inequality for Gaussian-smoothed laws.
- `klDiv_smLaw_gam`: exact Gaussian divergence identity (eq. (5) of the paper).
- `diffEnt_le_gaussEnt`, `diffEnt_ge_gaussEnt`: Gaussian maximum entropy and noise lower bound.
- `phi_midpoint`: log-sum-exp midpoint convexity for `y ↦ log p(y) + ‖y‖² / (2v)` (Lemma 2 core).
-/

open MeasureTheory ProbabilityTheory Real InformationTheory
open scoped ENNReal NNReal BigOperators
open InfoTheory.PaperProofs.TwoWayRelayStrictConverse

namespace InfoTheory.PaperProofs.ComputeAndForwardMacBounds

variable {n : ℕ}

/-! ### Finite second moment -/

/-- A measure on `ℝⁿ` has finite second moment. -/
def HasFinSecMom (μ : Measure (V n)) : Prop := Integrable (nsq : V n → ℝ) μ

/-- Second moment `E[‖X‖²]` of a measure on `ℝⁿ`. -/
noncomputable def secMom (μ : Measure (V n)) : ℝ := ∫ x, nsq x ∂μ

lemma secMom_nonneg (μ : Measure (V n)) : 0 ≤ secMom μ :=
  integral_nonneg nsq_nonneg

lemma hasFinSecMom_dirac (a : V n) : HasFinSecMom (Measure.dirac a) :=
  integrable_dirac (by simp)

lemma secMom_dirac (a : V n) : secMom (Measure.dirac a) = nsq a := by
  unfold secMom; simp

lemma hasFinSecMom_gam (v : ℝ) : HasFinSecMom (gam n v) := integrable_nsq_gam

lemma secMom_gam {v : ℝ} (hv : 0 ≤ v) : secMom (gam n v) = n * v := integral_nsq_gam hv

/-! ### Gaussian-smoothed density and law -/

/-- Density of `X + √v Z` where `X ~ μ` and `Z ~ N(0, I_n)` are independent. -/
noncomputable def smPdf (μ : Measure (V n)) (v : ℝ) (y : V n) : ℝ :=
  ∫ x, gd v (y - x) ∂μ

/-- Law of `X + √v Z` as a measure with density `smPdf μ v` against Lebesgue measure. -/
noncomputable def smLaw (μ : Measure (V n)) (v : ℝ) : Measure (V n) :=
  volume.withDensity fun y => ENNReal.ofReal (smPdf μ v y)

lemma integrable_gd_sub (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    (y : V n) : Integrable (fun x => gd v (y - x)) μ := by
  refine (integrable_const (Real.exp (-lz n v))).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gd_pos hv _)]
  exact gd_le hv _

lemma smPdf_nonneg (μ : Measure (V n)) {v : ℝ} (hv : 0 < v) (y : V n) :
    0 ≤ smPdf μ v y :=
  integral_nonneg fun x => gd_nonneg hv _

lemma smPdf_pos (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) (y : V n) :
    0 < smPdf μ v y := by
  have hint := integrable_gd_sub μ hv y
  have hnn : 0 ≤ smPdf μ v y := smPdf_nonneg μ hv y
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    have hae : (fun x => gd v (y - x)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => gd_nonneg hv _) hint).mp h0.symm
    have hfalse : ∀ᵐ x ∂μ, False := hae.mono fun x hx => (gd_pos hv (y - x)).ne' hx
    exact (ae_iff.mp hfalse) |> fun h => by
      have h0' : (μ Set.univ) = 0 := by
        simpa [Set.compl_empty] using h
      simp at h0'
  · exact hpos

lemma smPdf_le (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) (y : V n) :
    smPdf μ v y ≤ Real.exp (-lz n v) := by
  calc smPdf μ v y ≤ ∫ _x, Real.exp (-lz n v) ∂μ :=
        integral_mono (integrable_gd_sub μ hv y) (integrable_const _) fun x => gd_le hv _
    _ = Real.exp (-lz n v) := by simp

lemma log_smPdf_le (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) (y : V n) :
    Real.log (smPdf μ v y) ≤ -lz n v := by
  have h := Real.log_le_log (smPdf_pos μ hv y) (smPdf_le μ hv y)
  rwa [Real.log_exp] at h

@[fun_prop] lemma measurable_dot_pair : Measurable (fun p : V n × V n => dot p.1 p.2) := by
  unfold dot; fun_prop

@[fun_prop] lemma measurable_dot_left (y : V n) : Measurable (fun x : V n => dot y x) := by
  unfold dot; fun_prop

@[fun_prop] lemma measurable_smPdf (μ : Measure (V n)) [SFinite μ] (v : ℝ) :
    Measurable (smPdf μ v) := by
  unfold smPdf
  have hsm : StronglyMeasurable (Function.uncurry fun y x : V n => gd v (y - x)) :=
    (continuous_gd v |>.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  exact hsm.integral_prod_right.measurable

/-- Elementary Jensen inequality for `exp` on a probability space: `exp (∫ f ∂μ) ≤ ∫ exp (f x) ∂μ`. -/
lemma exp_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hexp : Integrable (fun x => Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  set m := ∫ x, f x ∂μ
  have hpt : ∀ x, Real.exp m * (1 + (f x - m)) ≤ Real.exp (f x) := fun x => by
    have h1 := Real.add_one_le_exp (f x - m)
    have h2 : Real.exp m * Real.exp (f x - m) = Real.exp (f x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos : 0 ≤ Real.exp m := (Real.exp_pos m).le
    nlinarith
  have hi_sub : Integrable (fun x => f x - m) μ := hf.fun_sub (integrable_const m)
  have hi_lhs : Integrable (fun x => Real.exp m * (1 + (f x - m))) μ :=
    ((integrable_const (1 : ℝ)).add hi_sub).const_mul (Real.exp m)
  have hmono := integral_mono hi_lhs hexp hpt
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hi_sub,
    integral_sub hf (integrable_const m)] at hmono
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, m, sub_self, add_zero,
    mul_one] at hmono
  exact hmono

/-- Jensen lower bound on `log (smPdf μ v y)`. -/
lemma log_smPdf_ge (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    (hm : HasFinSecMom μ) (y : V n) :
    -lz n v - (2 * nsq y + 2 * secMom μ) / (2 * v) ≤ Real.log (smPdf μ v y) := by
  have hint_sub : Integrable (fun x => -(nsq (y - x) / (2 * v))) μ := by
    have hdom : Integrable (fun x => (2 * nsq y + 2 * nsq x) / (2 * v)) μ :=
      ((integrable_const (2 * nsq y)).add (hm.const_mul 2)).div_const (2 * v)
    refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg (nsq_nonneg _) (by positivity))]
    exact div_le_div_of_nonneg_right (nsq_sub_le y x) (by positivity)
  have hint_exp : Integrable (fun x => Real.exp (-(nsq (y - x) / (2 * v)))) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (div_nonneg (nsq_nonneg _) (by positivity))
  have hj := exp_integral_le hint_sub hint_exp
  have hpref : 0 < (1 / √(2 * π * v)) ^ n := by positivity
  have hsm : smPdf μ v y = (1 / √(2 * π * v)) ^ n * ∫ x, Real.exp (-(nsq (y - x) / (2 * v))) ∂μ := by
    unfold smPdf gd
    rw [← integral_const_mul]
    congr 1; funext x; ring_nf
  have hlog_pref : Real.log ((1 / √(2 * π * v)) ^ n) = -lz n v := by
    have h2 : 0 < 2 * π * v := by positivity
    unfold lz
    rw [Real.log_pow, one_div, Real.log_inv, Real.log_sqrt h2.le]; ring
  have hbound : ∫ x, -(nsq (y - x) / (2 * v)) ∂μ ≥ -(2 * nsq y + 2 * secMom μ) / (2 * v) := by
    have h1 : ∫ x, nsq (y - x) ∂μ ≤ 2 * nsq y + 2 * secMom μ := by
      have hi1 : Integrable (fun x => nsq (y - x)) μ := by
        refine ((integrable_const (2 * nsq y)).add (hm.const_mul 2)).mono' (by fun_prop)
          (ae_of_all _ fun x => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
        exact nsq_sub_le y x
      calc ∫ x, nsq (y - x) ∂μ ≤ ∫ x, (2 * nsq y + 2 * nsq x) ∂μ :=
            integral_mono hi1 ((integrable_const _).add (hm.const_mul 2)) (nsq_sub_le y)
        _ = 2 * nsq y + 2 * secMom μ := by
            rw [integral_add (integrable_const (2 * nsq y)) (hm.const_mul 2),
              integral_const_mul 2 (nsq : V n → ℝ)]
            simp [secMom]
    have h2 : ∫ x, -(nsq (y - x) / (2 * v)) ∂μ = -(∫ x, nsq (y - x) ∂μ) / (2 * v) := by
      rw [integral_neg, integral_div]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right (neg_le_neg h1) (by positivity)
  have hpos_int : 0 < ∫ x, Real.exp (-(nsq (y - x) / (2 * v))) ∂μ :=
    lt_of_lt_of_le (Real.exp_pos _) hj
  rw [hsm, Real.log_mul hpref.ne' hpos_int.ne', hlog_pref]
  have hlog_j := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at hlog_j
  have hneg : -(2 * nsq y + 2 * secMom μ) / (2 * v) = -((2 * nsq y + 2 * secMom μ) / (2 * v)) := by ring
  linarith

lemma smPdf_dirac (a : V n) (v : ℝ) (y : V n) : smPdf (Measure.dirac a) v y = gd v (y - a) := by
  unfold smPdf
  exact integral_dirac (fun x => gd v (y - x)) a

/-- `lintegral` against `smLaw μ v` equals the convolution integral `∫ μ(dx) ∫ gam(dz) h(x + z)`. -/
lemma lintegral_smLaw (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    {h : V n → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂(smLaw μ v) = ∫⁻ x, ∫⁻ z, h (x + z) ∂(gam n v) ∂μ := by
  unfold smLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_smPdf μ v).ennreal_ofReal hh]
  simp only [Pi.mul_apply]
  have hsm : ∀ y, ENNReal.ofReal (smPdf μ v y) = ∫⁻ x, ENNReal.ofReal (gd v (y - x)) ∂μ := fun y =>
    ofReal_integral_eq_lintegral_ofReal (integrable_gd_sub μ hv y) (ae_of_all _ fun _ => gd_nonneg hv _)
  simp_rw [hsm]
  have hmul : ∀ y, (∫⁻ x, ENNReal.ofReal (gd v (y - x)) ∂μ) * h y =
      ∫⁻ x, ENNReal.ofReal (gd v (y - x)) * h y ∂μ := fun y =>
    (lintegral_mul_const _ (by fun_prop)).symm
  simp_rw [hmul]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun x => ?_
  have hshift := lintegral_gam_shift hv hh x
  rw [hshift]
  refine lintegral_congr fun y => mul_comm _ _

lemma smLaw_eq_map (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    smLaw μ v = (μ.prod (gam n v)).map (fun p => p.1 + p.2) := by
  refine Measure.ext fun s hs => ?_
  let addF : V n × V n → V n := fun p => p.1 + p.2
  have hadd : Measurable addF := by fun_prop
  rw [Measure.map_apply hadd hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (hadd hs)]
  change ∫⁻ a, s.indicator (fun _ => (1 : ℝ≥0∞)) a ∂smLaw μ v =
    ∫⁻ a, (addF ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) a ∂(μ.prod (gam n v))
  rw [lintegral_smLaw μ hv (measurable_const.indicator hs),
    lintegral_prod _ (measurable_const.indicator (hadd hs)).aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun z => ?_
  by_cases h : x + z ∈ s <;> simp [Set.indicator, addF, h]

lemma isProb_smLaw (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) :
    IsProbabilityMeasure (smLaw μ v) := ⟨by
  have hadd : Measurable (fun p : V n × V n => p.1 + p.2) := by fun_prop
  rw [smLaw_eq_map μ hv, Measure.map_apply hadd MeasurableSet.univ]
  simp⟩

lemma smLaw_dirac_zero {v : ℝ} (hv : 0 < v) : smLaw (Measure.dirac (0 : V n)) v = gam n v := by
  rw [smLaw_eq_map _ hv]
  refine Measure.ext fun s hs => ?_
  let addF : V n × V n → V n := fun p => p.1 + p.2
  have hadd : Measurable addF := by fun_prop
  rw [Measure.map_apply hadd hs, ← lintegral_indicator_one (hadd hs)]
  change ∫⁻ a, (addF ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) a ∂((Measure.dirac 0).prod (gam n v)) =
    (gam n v) s
  rw [lintegral_prod _ (measurable_const.indicator (hadd hs)).aemeasurable, lintegral_dirac]
  have heq : (fun z : V n => (addF ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) (0, z)) =
      s.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext z; by_cases h : z ∈ s <;> simp [Set.indicator, addF, h]
  rw [heq]
  exact lintegral_indicator_one hs

lemma integrable_smLaw_iff (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    {f : V n → ℝ} (hf : Measurable f) :
    Integrable f (smLaw μ v) ↔ Integrable (fun p : V n × V n => f (p.1 + p.2)) (μ.prod (gam n v)) := by
  rw [smLaw_eq_map μ hv]
  exact integrable_map_measure hf.aestronglyMeasurable (by fun_prop)

lemma integral_smLaw (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    {f : V n → ℝ} (hf : Measurable f) :
    ∫ y, f y ∂(smLaw μ v) = ∫ p, f (p.1 + p.2) ∂(μ.prod (gam n v)) := by
  rw [smLaw_eq_map μ hv]
  exact integral_map (by fun_prop) hf.aestronglyMeasurable

lemma hasFinSecMom_smLaw (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    (hm : HasFinSecMom μ) : HasFinSecMom (smLaw μ v) := by
  unfold HasFinSecMom
  rw [integrable_smLaw_iff μ hv measurable_nsq]
  have h1 : Integrable (fun p : V n × V n => 2 * nsq p.1) (μ.prod (gam n v)) :=
    (hm.const_mul 2).comp_fst (gam n v)
  have h2 : Integrable (fun p : V n × V n => 2 * nsq p.2) (μ.prod (gam n v)) :=
    (integrable_nsq_gam.const_mul 2).comp_snd μ
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
  exact nsq_add_le p.1 p.2

lemma integral_coord_gam_zero (v : ℝ) (i : Fin n) : ∫ z : V n, z i ∂(gam n v) = 0 := by
  have heval : MeasurePreserving (fun z : V n => z i) (gam n v) (gaussianReal 0 v.toNNReal) :=
    measurePreserving_eval (fun _ : Fin n => gaussianReal 0 v.toNNReal) i
  have h1 : ∫ z : V n, z i ∂(gam n v) = ∫ t : ℝ, t ∂(gaussianReal 0 v.toNNReal) := by
    rw [← heval.map_eq]
    exact (integral_map (μ := gam n v) (measurable_pi_apply i).aemeasurable
      aestronglyMeasurable_id).symm
  rw [h1, integral_id_gaussianReal]

lemma secMom_smLaw (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    (hm : HasFinSecMom μ) : secMom (smLaw μ v) = secMom μ + n * v := by
  unfold secMom
  rw [integral_smLaw μ hv measurable_nsq]
  have hrew : (fun p : V n × V n => nsq (p.1 + p.2)) =
      fun p => nsq p.1 + 2 * dot p.1 p.2 + nsq p.2 := funext fun p => nsq_add p.1 p.2
  rw [hrew]
  have h1 : Integrable (fun p : V n × V n => nsq p.1) (μ.prod (gam n v)) := hm.comp_fst (gam n v)
  have h2 : Integrable (fun p : V n × V n => nsq p.2) (μ.prod (gam n v)) :=
    integrable_nsq_gam.comp_snd μ
  have hdot : Integrable (fun p : V n × V n => 2 * dot p.1 p.2) (μ.prod (gam n v)) := by
    refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    simp only [Pi.add_apply]
    have := abs_dot_le p.1 p.2
    linarith
  have h1dot : Integrable (fun p : V n × V n => nsq p.1 + 2 * dot p.1 p.2) (μ.prod (gam n v)) :=
    h1.add hdot
  rw [integral_add h1dot h2, integral_add h1 hdot]
  have hi1 : ∫ p : V n × V n, nsq p.1 ∂(μ.prod (gam n v)) = secMom μ := by
    rw [integral_prod _ h1]; simp [secMom]
  have hi2 : ∫ p : V n × V n, nsq p.2 ∂(μ.prod (gam n v)) = n * v := by
    rw [integral_prod _ h2]; simp [integral_nsq_gam hv.le]
  have hidot : ∫ p : V n × V n, 2 * dot p.1 p.2 ∂(μ.prod (gam n v)) = 0 := by
    rw [integral_prod _ hdot]
    have hinner : ∀ x : V n, ∫ z : V n, 2 * dot x z ∂(gam n v) = 0 := fun x => by
      rw [integral_const_mul]
      unfold dot
      rw [integral_finsetSum _ fun i _ => ?_]
      · simp [integral_const_mul, integral_coord_gam_zero]
      · refine ((integrable_const (1 : ℝ)).add (Bridge.integrable_sq_coord_awgnNoise v i)).const_mul
          (|x i|) |>.mono' ((measurable_const.mul (measurable_pi_apply i)).aestronglyMeasurable)
          (ae_of_all _ fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have hsq : |z i| ≤ 1 + (z i) ^ 2 := by
          have : 0 ≤ (|z i| - 1) ^ 2 := sq_nonneg _
          nlinarith [sq_abs (z i)]
        exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    simp [hinner]
  rw [hi1, hi2, hidot, add_zero]
  rfl

/-- `log (smPdf μ v)` is integrable against any finite-second-moment probability measure `ν`. -/
lemma integrable_log_smPdf (μ ν : Measure (V n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v : ℝ} (hv : 0 < v) (hm : HasFinSecMom μ) (hν : HasFinSecMom ν) :
    Integrable (fun y => Real.log (smPdf μ v y)) ν := by
  refine integrable_of_between (measurable_smPdf μ v).log.aestronglyMeasurable
    (hl := ((integrable_const (-lz n v)).sub
      (((hν.const_mul 2).add (integrable_const (2 * secMom μ))).div_const (2 * v))))
    (hu := integrable_const (-lz n v))
    (ae_of_all _ fun y => log_smPdf_ge μ hv hm y)
    (ae_of_all _ fun y => log_smPdf_le μ hv y)

/-! ### Differential entropy, entropy power, and Gibbs / Gaussian identities -/

/-- Differential entropy `h(X + √v Z)` in nats. -/
noncomputable def diffEnt (μ : Measure (V n)) (v : ℝ) : ℝ :=
  -∫ y, Real.log (smPdf μ v y) ∂(smLaw μ v)

/-- Gaussian differential entropy `h(N(0, v I_n)) = (n/2) ln(2π e v)` in nats. -/
noncomputable def gaussEnt (n : ℕ) (v : ℝ) : ℝ :=
  (n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * v)

/-- Entropy power per dimension `N(X + √v Z) = (2π e)⁻¹ exp((2/n) h(X + √v Z))`. -/
noncomputable def entPower (n : ℕ) (μ : Measure (V n)) (v : ℝ) : ℝ :=
  (2 * π * Real.exp 1)⁻¹ * Real.exp (2 / (n : ℝ) * diffEnt μ v)

lemma gaussEnt_eq_lz (n : ℕ) {v : ℝ} (hv : 0 < v) :
    gaussEnt n v = lz n v + (n : ℝ) / 2 := by
  unfold gaussEnt lz
  have h1 : 2 * π * Real.exp 1 * v = (2 * π * v) * Real.exp 1 := by ring
  rw [h1, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma diffEnt_dirac (a : V n) {v : ℝ} (hv : 0 < v) :
    diffEnt (Measure.dirac a) v = gaussEnt n v := by
  unfold diffEnt
  rw [integral_smLaw (Measure.dirac a) hv (by fun_prop)]
  simp only [smPdf_dirac]
  have hrew : (fun p : V n × V n => Real.log (gd v (p.1 + p.2 - a))) =
      fun p => -lz n v - nsq (p.1 + p.2 - a) / (2 * v) := funext fun p => log_gd hv _
  rw [hrew, integral_prod]
  · simp only [integral_dirac, add_sub_cancel_left]
    rw [integral_sub (integrable_const _) (integrable_nsq_gam.div_const _), integral_div,
      integral_nsq_gam hv.le]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [gaussEnt_eq_lz n hv]
    field_simp [hv.ne']
    ring
  · refine (integrable_const _).sub ?_
    have h1 : Integrable (fun p : V n × V n => nsq (p.1 - a)) ((Measure.dirac a).prod (gam n v)) :=
      (integrable_dirac (f := fun x : V n => nsq (x - a)) (by simp)).comp_fst (gam n v)
    have h2 : Integrable (fun p : V n × V n => nsq p.2) ((Measure.dirac a).prod (gam n v)) :=
      integrable_nsq_gam.comp_snd _
    refine ((h1.const_mul 2).add (h2.const_mul 2)).div_const (2 * v) |>.mono'
      ((measurable_nsq.comp ((measurable_fst.add measurable_snd).sub measurable_const)).div_const (2 * v)).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    change ‖nsq (p.1 + p.2 - a) / (2 * v)‖ ≤ (2 * nsq (p.1 - a) + 2 * nsq p.2) / (2 * v)
    rw [Real.norm_of_nonneg (div_nonneg (nsq_nonneg _) (by positivity))]
    have hsplit : p.1 + p.2 - a = (p.1 - a) + p.2 := by abel
    rw [hsplit]
    exact div_le_div_of_nonneg_right (nsq_add_le (p.1 - a) p.2) (by positivity)

lemma entPower_pos (n : ℕ) (μ : Measure (V n)) (v : ℝ) : 0 < entPower n μ v := by
  unfold entPower; positivity

lemma entPower_dirac {n : ℕ} (hn : 0 < n) (a : V n) {v : ℝ} (hv : 0 < v) :
    entPower n (Measure.dirac a) v = v := by
  unfold entPower
  rw [diffEnt_dirac a hv, gaussEnt]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : 2 / (n : ℝ) * ((n : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * v)) =
      Real.log (2 * π * Real.exp 1 * v) := by field_simp [hn']
  rw [h1, Real.exp_log (by positivity)]
  field_simp

/-- Gibbs' inequality for Gaussian-smoothed densities: `h(ν_w) ≤ -E_{ν_w}[log p_{μ, v}]`. -/
theorem diffEnt_le_crossEnt (μ ν : Measure (V n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hm : HasFinSecMom μ) (hν : HasFinSecMom ν) :
    diffEnt ν w ≤ -∫ y, Real.log (smPdf μ v y) ∂(smLaw ν w) := by
  have hprob : IsProbabilityMeasure (smLaw ν w) := isProb_smLaw ν hw
  have hprobμ : IsProbabilityMeasure (smLaw μ v) := isProb_smLaw μ hv
  have hm_sm := hasFinSecMom_smLaw ν hw hν
  have hint_μ := integrable_log_smPdf μ (smLaw ν w) hv hm hm_sm
  have hint_ν := integrable_log_smPdf ν (smLaw ν w) hw hν hm_sm
  have hgibbs := integral_log_nonpos (μ := smLaw ν w)
    (X := fun y => smPdf μ v y / smPdf ν w y)
    ((measurable_smPdf μ v).div (measurable_smPdf ν w)).aestronglyMeasurable
    (ae_of_all _ fun y => div_pos (smPdf_pos μ hv y) (smPdf_pos ν hw y))
    (by
      unfold smLaw
      rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_smPdf ν w).ennreal_ofReal
        (by fun_prop : Measurable fun y => ENNReal.ofReal (smPdf μ v y / smPdf ν w y))]
      simp only [Pi.mul_apply]
      have hrew : ∀ y, ENNReal.ofReal (smPdf ν w y) * ENNReal.ofReal (smPdf μ v y / smPdf ν w y) =
          ENNReal.ofReal (smPdf μ v y) := fun y => by
        rw [← ENNReal.ofReal_mul (smPdf_pos ν hw y).le, mul_div_cancel₀ _ (smPdf_pos ν hw y).ne']
      simp_rw [hrew]
      have h1 : ∫⁻ y, ENNReal.ofReal (smPdf μ v y) ∂volume = (smLaw μ v) Set.univ := by
        unfold smLaw
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [h1, measure_univ])
  have hsplit : ∫ y, Real.log (smPdf μ v y / smPdf ν w y) ∂(smLaw ν w) =
      ∫ y, Real.log (smPdf μ v y) ∂(smLaw ν w) - ∫ y, Real.log (smPdf ν w y) ∂(smLaw ν w) := by
    rw [← integral_sub hint_μ hint_ν]
    refine integral_congr_ae (ae_of_all _ fun y => Real.log_div (smPdf_pos μ hv y).ne'
      (smPdf_pos ν hw y).ne')
  rw [hsplit] at hgibbs
  unfold diffEnt
  linarith

/-- **Gaussian divergence identity (eq. (5))**:
`D(smLaw μ w ‖ G_v) = h(G_v) - h(smLaw μ w) - (n v - E[‖Q‖²]) / (2v)`. -/
theorem klDiv_smLaw_gam (μ : Measure (V n)) [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hm : HasFinSecMom μ) :
    klDiv (smLaw μ w) (gam n v) ≠ ⊤ ∧
      (klDiv (smLaw μ w) (gam n v)).toReal =
        gaussEnt n v - diffEnt μ w - (n * v - secMom (smLaw μ w)) / (2 * v) := by
  haveI hprob : IsProbabilityMeasure (smLaw μ w) := isProb_smLaw μ hw
  have hm_sm := hasFinSecMom_smLaw μ hw hm
  have hac : smLaw μ w ≪ gam n v := by
    unfold smLaw
    rw [gam_eq_withDensity hv]
    refine Measure.AbsolutelyContinuous.trans (withDensity_absolutelyContinuous _ _) ?_
    refine Measure.AbsolutelyContinuous.mk fun s hs hzero => ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_gd v).ennreal_ofReal] at hzero
    have hae : ∀ᵐ x ∂(volume.restrict s), False := hzero.mono fun x hx =>
      (ENNReal.ofReal_pos.mpr (gd_pos hv x)).ne' hx
    simpa [ae_iff, Measure.restrict_apply_univ] using hae
  have hrn : (smLaw μ w).rnDeriv (gam n v) =ᵐ[smLaw μ w]
      fun y => ENNReal.ofReal (smPdf μ w y / gd v y) := by
    have h1 : (smLaw μ w).rnDeriv volume =ᵐ[volume] fun y => ENNReal.ofReal (smPdf μ w y) :=
      Measure.rnDeriv_withDensity volume (measurable_smPdf μ w).ennreal_ofReal
    have h2 : (gam n v).rnDeriv volume =ᵐ[volume] fun y => ENNReal.ofReal (gd v y) := by
      rw [gam_eq_withDensity hv]
      exact Measure.rnDeriv_withDensity volume (measurable_gd v).ennreal_ofReal
    have h3 : (smLaw μ w).rnDeriv (gam n v) * (gam n v).rnDeriv volume =ᵐ[volume]
        (smLaw μ w).rnDeriv volume :=
      Measure.rnDeriv_mul_rnDeriv hac
    have hac_vol : smLaw μ w ≪ volume := withDensity_absolutelyContinuous _ _
    filter_upwards [hac_vol.ae_le h1, hac_vol.ae_le h2, hac_vol.ae_le h3] with y hy1 hy2 hy3
    simp only [Pi.mul_apply] at hy3
    rw [hy1, hy2] at hy3
    have hgd_pos : ENNReal.ofReal (gd v y) ≠ 0 := (ENNReal.ofReal_pos.mpr (gd_pos hv y)).ne'
    have hgd_top : ENNReal.ofReal (gd v y) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.ofReal_div_of_pos (gd_pos hv y)]
    exact (ENNReal.eq_div_iff hgd_pos hgd_top).mpr (by rw [mul_comm]; exact hy3)
  have hllr : llr (smLaw μ w) (gam n v) =ᵐ[smLaw μ w]
      fun y => Real.log (smPdf μ w y) - Real.log (gd v y) := by
    filter_upwards [hrn] with y hy
    unfold llr
    rw [hy, ENNReal.toReal_ofReal (div_nonneg (smPdf_pos μ hw y).le (gd_pos hv y).le),
      Real.log_div (smPdf_pos μ hw y).ne' (gd_pos hv y).ne']
  have hint_log_gd : Integrable (fun y => Real.log (gd v y)) (smLaw μ w) := by
    have hrew : (fun y => Real.log (gd v y)) = fun y => -lz n v - nsq y / (2 * v) :=
      funext fun y => log_gd hv y
    rw [hrew]
    exact (integrable_const _).sub (hm_sm.div_const _)
  have hint_log_sm := integrable_log_smPdf μ (smLaw μ w) hw hm hm_sm
  have hint_llr : Integrable (llr (smLaw μ w) (gam n v)) (smLaw μ w) := by
    rw [integrable_congr hllr]; exact hint_log_sm.sub hint_log_gd
  refine ⟨klDiv_ne_top hac hint_llr, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_sub hint_log_sm hint_log_gd]
  have hgd_int : ∫ y, Real.log (gd v y) ∂(smLaw μ w) = -lz n v - secMom (smLaw μ w) / (2 * v) := by
    have hrew : (fun y => Real.log (gd v y)) = fun y => -lz n v - nsq y / (2 * v) :=
      funext fun y => log_gd hv y
    rw [hrew, integral_sub (integrable_const _) (hm_sm.div_const _), integral_div]
    simp [secMom]
  rw [hgd_int, gaussEnt_eq_lz n hv]
  unfold diffEnt
  field_simp [hv.ne']
  ring

/-- **Gaussian maximum entropy**: if `E[‖Q‖²] ≤ n v`, then `h(Q) ≤ h(G_v)`. -/
theorem diffEnt_le_gaussEnt (μ : Measure (V n)) [IsProbabilityMeasure μ] {v w : ℝ}
    (hv : 0 < v) (hw : 0 < w) (hm : HasFinSecMom μ) (hsec : secMom (smLaw μ w) ≤ n * v) :
    diffEnt μ w ≤ gaussEnt n v := by
  have ⟨_, hkl⟩ := klDiv_smLaw_gam μ hv hw hm
  have hnn : 0 ≤ (klDiv (smLaw μ w) (gam n v)).toReal := ENNReal.toReal_nonneg
  have hdiff : 0 ≤ (n * v - secMom (smLaw μ w)) / (2 * v) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Noise lower bound on differential entropy: `h(X + √v Z) ≥ h(√v Z)`. -/
theorem diffEnt_ge_gaussEnt (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ}
    (hv : 0 < v) (hm : HasFinSecMom μ) :
    gaussEnt n v ≤ diffEnt μ v := by
  haveI hprob : IsProbabilityMeasure (smLaw μ v) := isProb_smLaw μ hv
  have hm_sm := hasFinSecMom_smLaw μ hv hm
  have hlog_sm := integrable_log_smPdf μ (smLaw μ v) hv hm hm_sm
  have hle : ∫ y, Real.log (smPdf μ v y) ∂(smLaw μ v) ≤ -gaussEnt n v := by
    rw [integral_smLaw μ hv (measurable_smPdf μ v).log]
    have hint_prod : Integrable (fun p : V n × V n => Real.log (smPdf μ v (p.1 + p.2)))
        (μ.prod (gam n v)) := (integrable_smLaw_iff μ hv (measurable_smPdf μ v).log).mp hlog_sm
    rw [integral_prod _ hint_prod]
    have hpt : ∀ x : V n, ∫ z, Real.log (smPdf μ v (x + z)) ∂(gam n v) ≤ -gaussEnt n v := fun x => by
      haveI : IsProbabilityMeasure (smLaw (Measure.dirac x) v) := isProb_smLaw (Measure.dirac x) hv
      have hgibbs := diffEnt_le_crossEnt μ (Measure.dirac x) hv hv hm (hasFinSecMom_dirac x)
      rw [diffEnt_dirac x hv, integral_smLaw (Measure.dirac x) hv (measurable_smPdf μ v).log] at hgibbs
      have hi_dir : Integrable (fun p : V n × V n => Real.log (smPdf μ v (p.1 + p.2)))
          ((Measure.dirac x).prod (gam n v)) :=
        (integrable_smLaw_iff (Measure.dirac x) hv (measurable_smPdf μ v).log).mp
          (integrable_log_smPdf μ (smLaw (Measure.dirac x) v) hv hm
            (hasFinSecMom_smLaw _ hv (hasFinSecMom_dirac x)))
      rw [integral_prod _ hi_dir, integral_dirac] at hgibbs
      linarith
    calc ∫ x, ∫ z, Real.log (smPdf μ v (x + z)) ∂(gam n v) ∂μ
        ≤ ∫ _x, -gaussEnt n v ∂μ :=
          integral_mono hint_prod.integral_prod_left (integrable_const _) hpt
      _ = -gaussEnt n v := by simp
  unfold diffEnt
  linarith

/-! ### Log-sum-exp midpoint convexity (Lemma 2 core) -/

/-- The log-sum-exp potential `φ(y) = log p_{μ, v}(y) + ‖y‖² / (2v)`. -/
noncomputable def phi (μ : Measure (V n)) (v : ℝ) (y : V n) : ℝ :=
  Real.log (smPdf μ v y) + nsq y / (2 * v)

/-- **Cauchy–Schwarz for nonnegative bounded measurable functions** on a probability space. -/
lemma integral_sqrt_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : Integrable (fun x => √(f x) * √(g x)) μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ x, √(f x) * √(g x) ∂μ) ^ 2 ≤ (∫ x, f x ∂μ) * (∫ x, g x ∂μ) := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ x, f x ∂μ) - 2 * t * (∫ x, √(f x) * √(g x) ∂μ) +
      (∫ x, g x ∂μ) := fun t => by
    have hpt : ∀ x, 0 ≤ t ^ 2 * f x - 2 * t * (√(f x) * √(g x)) + g x := fun x => by
      have hsq : (t * √(f x) - √(g x)) ^ 2 =
          t ^ 2 * (√(f x)) ^ 2 - 2 * t * (√(f x) * √(g x)) + (√(g x)) ^ 2 := by ring
      rw [Real.sq_sqrt (hf0 x), Real.sq_sqrt (hg0 x)] at hsq
      linarith [sq_nonneg (t * √(f x) - √(g x))]
    have h0 : 0 ≤ ∫ x, (t ^ 2 * f x - 2 * t * (√(f x) * √(g x)) + g x) ∂μ :=
      integral_nonneg hpt
    have hi12 : Integrable (fun x => t ^ 2 * f x - 2 * t * (√(f x) * √(g x))) μ :=
      (hf.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))
    rw [integral_add hi12 hg, integral_sub (hf.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  set A := ∫ x, f x ∂μ
  set B := ∫ x, √(f x) * √(g x) ∂μ
  set C := ∫ x, g x ∂μ
  have hA : 0 ≤ A := integral_nonneg hf0
  rcases hA.eq_or_lt with hA0 | hApos
  · have hC : 0 ≤ C := integral_nonneg hg0
    have hB0 : B = 0 := by
      by_contra hne
      have h := hquad ((C + 1) / (2 * B))
      rw [← hA0] at h
      have hcancel : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
      linarith
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (B / A)
    have hsimpl : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp [hApos.ne']; ring
    rw [hsimpl] at h
    have h2 : B ^ 2 / A ≤ C := by linarith
    have h3 := (div_le_iff₀ hApos).mp h2
    linarith

/-- **Log-sum-exp midpoint convexity**: `φ((y₁ + y₂)/2) ≤ ½ (φ(y₁) + φ(y₂))`. -/
theorem phi_midpoint (μ : Measure (V n)) [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v)
    (y₁ y₂ : V n) :
    phi μ v ((1 / 2 : ℝ) • (y₁ + y₂)) ≤ (1 / 2 : ℝ) * (phi μ v y₁ + phi μ v y₂) := by
  let F : V n → V n → ℝ := fun y x => Real.exp (dot y x / v - nsq x / (2 * v))
  have hF_pos : ∀ y x, 0 < F y x := fun y x => Real.exp_pos _
  have hF_meas : ∀ y, Measurable (F y) := fun y =>
    (((measurable_dot_left y).div_const v).sub (measurable_nsq.div_const (2 * v))).exp
  have hF_eq : ∀ y x, gd v (y - x) * Real.exp (nsq y / (2 * v)) =
      (1 / √(2 * π * v)) ^ n * F y x := fun y x => by
    unfold gd F
    rw [mul_assoc, ← Real.exp_add, nsq_sub]
    congr 2
    field_simp [hv.ne']; ring
  have hF_int : ∀ y, Integrable (F y) μ := fun y => by
    have hbdd : ∀ x, F y x ≤ Real.exp (nsq y / (2 * v)) := fun x => by
      dsimp only [F]
      rw [Real.exp_le_exp]
      have hnn : 0 ≤ nsq (y - x) / (2 * v) := div_nonneg (nsq_nonneg _) (by positivity)
      have hdiff : dot y x / v - nsq x / (2 * v) - nsq y / (2 * v) = -(nsq (y - x) / (2 * v)) := by
        rw [nsq_sub]; field_simp [hv.ne']; ring
      linarith
    refine (integrable_const (Real.exp (nsq y / (2 * v)))).mono' (hF_meas y).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hF_pos y x)]
    exact hbdd x
  have hmid : ∀ x, F ((1 / 2 : ℝ) • (y₁ + y₂)) x = √(F y₁ x) * √(F y₂ x) := fun x => by
    dsimp only [F]
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_half]
    congr 1
    rw [dot_smul_left, dot_add_left]
    ring
  have hcs := integral_sqrt_mul_sq_le (hF_int y₁) (hF_int y₂)
    (by simp_rw [← hmid]; exact hF_int _)
    (fun x => (hF_pos y₁ x).le) (fun x => (hF_pos y₂ x).le)
  simp_rw [← hmid] at hcs
  have hsm_F : ∀ y, smPdf μ v y * Real.exp (nsq y / (2 * v)) =
      (1 / √(2 * π * v)) ^ n * ∫ x, F y x ∂μ := fun y => by
    unfold smPdf
    rw [← integral_mul_const, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => hF_eq y x)
  have hI_pos : ∀ y, 0 < ∫ x, F y x ∂μ := fun y => by
    have h1 := hsm_F y
    have h2 : 0 < smPdf μ v y * Real.exp (nsq y / (2 * v)) :=
      mul_pos (smPdf_pos μ hv y) (Real.exp_pos _)
    have h3 : 0 < (1 / √(2 * π * v)) ^ n := by positivity
    nlinarith
  have hlog_phi : ∀ y, phi μ v y = Real.log ((1 / √(2 * π * v)) ^ n) + Real.log (∫ x, F y x ∂μ) :=
    fun y => by
      unfold phi
      have h1 : Real.log (smPdf μ v y * Real.exp (nsq y / (2 * v))) =
          Real.log (smPdf μ v y) + nsq y / (2 * v) := by
        rw [Real.log_mul (smPdf_pos μ hv y).ne' (Real.exp_pos _).ne', Real.log_exp]
      rw [← h1, hsm_F y, Real.log_mul (by positivity) (hI_pos y).ne']
  rw [hlog_phi, hlog_phi y₁, hlog_phi y₂]
  have hlog_cs := Real.log_le_log (sq_pos_of_pos (hI_pos _)) hcs
  rw [Real.log_pow, Real.log_mul (hI_pos y₁).ne' (hI_pos y₂).ne'] at hlog_cs
  have hcast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast] at hlog_cs
  linarith

end InfoTheory.PaperProofs.ComputeAndForwardMacBounds
