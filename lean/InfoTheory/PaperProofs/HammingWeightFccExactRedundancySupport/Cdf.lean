module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Auto

/-! # The square deficit identity -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

def cdf (p : ℝ → ℝ) (x : ℝ) := ∫ t in Iic x, p t

variable {p : ℝ → ℝ}
def crosses (p : ℝ → ℝ) (w : (ℝ × ℝ) × ℝ) :=
  (Ico w.1.1 w.1.2).indicator (fun _ => p w.1.1 * p w.1.2) w.2

theorem crosses_length (p : ℝ → ℝ) (z : ℝ × ℝ) :
    (∫ t, crosses p (z,t)) = max (z.2-z.1) 0 * (p z.1 * p z.2) := by
  dsimp only [crosses]
  rw [integral_indicator measurableSet_Ico,setIntegral_const, Real.volume_real_Ico,smul_eq_mul]

theorem Factor.crosses_int (hp : Factor p) :
    Integrable (crosses p) ((volume.prod volume).prod volume) := by
  have hm : AEStronglyMeasurable (crosses p) ((volume.prod volume).prod volume) := by
    exact (hp.int.mul_prod hp.int).1.comp_fst.indicator
      (show MeasurableSet {w : (ℝ × ℝ) × ℝ | w.1.1 ≤ w.2 ∧ w.2 < w.1.2} from
      (measurableSet_le measurable_fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst.snd))
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards with z
    exact (integrableOn_const (C := p z.1*p z.2) (measure_Ico_lt_top (μ := volume) (a := z.1) (b := z.2)).ne).integrable_indicator
      measurableSet_Ico
  refine hp.distance_int.mono' hm.norm.integral_prod_right' ?_
  filter_upwards with z
  have hn (t : ℝ) : 0 ≤ crosses p (z,t) :=
    indicator_nonneg (fun _ _ => mul_nonneg (hp.pos _) (hp.pos _)) _
  change |(∫ t, |crosses p (z,t)|)| ≤ |z.1-z.2| * (p z.1*p z.2)
  simp_rw [abs_of_nonneg (hn _)]

  rw [crosses_length,abs_of_nonneg (mul_nonneg (le_max_right _ _)
    (mul_nonneg (hp.pos _) (hp.pos _)))]
  exact mul_le_mul_of_nonneg_right (max_le (by rw [abs_sub_comm];exact le_abs_self _)
    (abs_nonneg _)) (mul_nonneg (hp.pos _) (hp.pos _))

theorem Factor.crosses_cdf (hp : Factor p) (t : ℝ) :
    (∫ z, crosses p (z,t) ∂volume.prod volume) = cdf p t * (1-cdf p t) := by
  have h (z : ℝ × ℝ) : crosses p (z,t) = (Iic t).indicator p z.1 * (Ioi t).indicator p z.2 := by
    by_cases h₁ : z.1 ≤ t <;> by_cases h₂ : t < z.2 <;>
      simp [crosses,indicator,mem_Ico,h₁,h₂]
  simp_rw [h]
  rw [integral_prod_mul ((Iic t).indicator p) ((Ioi t).indicator p),
    integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi]
  have he := intervalIntegral.integral_Iic_add_Ioi (b := t) hp.int.integrableOn hp.int.integrableOn
  rw [hp.mass] at he
  unfold cdf
  rw [← he,add_sub_cancel_left]

theorem Factor.cdf_int (hp : Factor p) :
    Integrable (fun x => cdf p x * (1-cdf p x)) := by
  simp_rw [← hp.crosses_cdf]
  exact hp.crosses_int.integral_prod_right

theorem Factor.distance_cdf (hp : Factor p) :
    moment (acor p) = 2 * ∫ x, cdf p x * (1-cdf p x) := by
  simp_rw [← hp.crosses_cdf]
  rw [← integral_prod_symm _ hp.crosses_int, integral_prod _ hp.crosses_int,hp.distance,← integral_prod _ hp.distance_int]
  let F (z : ℝ × ℝ) := ∫ t, crosses p (z,t)
  have hi : Integrable F (volume.prod volume) := hp.crosses_int.integral_prod_left
  rw [two_mul]
  conv_rhs => lhs; rw [← integral_prod_swap F]
  refine Eq.trans ?_ (integral_add hi.swap hi)
  apply integral_congr_ae
  filter_upwards with z
  dsimp [F,Function.comp_def]
  rw [crosses_length,crosses_length]
  simp only [Prod.fst_swap,Prod.snd_swap]
  rcases le_total z.1 z.2 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),
    abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem Factor.cdf_mem (hp : Factor p) (x : ℝ) : cdf p x ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg hp.pos,?_⟩
  rw [← hp.mass]
  exact setIntegral_le_integral hp.int (Eventually.of_forall hp.pos)

theorem Factor.cdf_mono (hp : Factor p) : Monotone (cdf p) :=
  fun _ _ h => setIntegral_mono_set hp.int.integrableOn (Eventually.of_forall hp.pos)
    (Eventually.of_forall (Iic_subset_Iic.mpr h))

theorem Factor.cdf_eq (hp : Factor p) (a : ℝ) :
    cdf p = fun x => (∫ t in a..x, p t) + cdf p a := by
  funext x
  unfold cdf
  rw [← intervalIntegral.integral_Iic_sub_Iic hp.int.integrableOn hp.int.integrableOn,sub_add_cancel]

theorem Factor.ac (hp : Factor p) (a b : ℝ) : AbsolutelyContinuousOnInterval (cdf p) a b := by
  rw [hp.cdf_eq a]
  exact ((hp.int.intervalIntegrable : IntervalIntegrable p volume a b).absolutelyContinuousOnInterval_intervalIntegral
    left_mem_uIcc).add (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)

theorem Factor.diff (hp : Factor p) (a b : ℝ) :
    ∀ᵐ x, x ∈ uIcc a b → HasDerivAt (cdf p) (p x) x := by
  filter_upwards [(hp.int.intervalIntegrable : IntervalIntegrable p volume a b).ae_hasDerivAt_integral] with x hx h
  rw [hp.cdf_eq a]
  exact (hx h a left_mem_uIcc).add_const _

theorem Factor.cont (hp : Factor p) : Continuous (cdf p) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (hp.ac (x-1) (x+1)).continuousOn.continuousAt
    (mem_of_superset (Icc_mem_nhds (by linarith : x-1 < x) (by linarith : x < x+1)) Icc_subset_uIcc)

theorem Factor.cdf_top (hp : Factor p) : Tendsto (cdf p) atTop (𝓝 1) := by
  have h : Tendsto (fun x => ∫ t in Ioi x, p t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have ht := (tendsto_const_nhds (x := 1)).sub h
  rw [sub_zero] at ht
  apply ht.congr
  intro t
  change 1 - (∫ x in Ioi t, p x) = _
  rw [← hp.mass,← intervalIntegral.integral_Iic_add_Ioi (b := t) hp.int.integrableOn
    hp.int.integrableOn,add_sub_cancel_right]
  rfl

def psi (u : ℝ) := √(u*(1-u))
def area (v : ℝ) := ∫ u in 0..v, psi u

theorem psi_le (u : ℝ) : |psi u| ≤ 1 := by
  rw [psi,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith [sq_nonneg (u-1/2)]⟩

theorem area_diff (u : ℝ) : HasDerivAt area (psi u) u := by
  have h : Continuous psi := by unfold psi; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem area_lip : LipschitzWith 1 area := by
  apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun x => (area_diff x).differentiableAt)
  intro x
  rw [(area_diff x).deriv]
  exact_mod_cast (show ‖psi x‖ ≤ (1 : ℝ) from psi_le _)

theorem area_one : area 1 = π/8 := by
  have h (x : ℝ) : psi x = √(1-(2*x-1)^2)/2 := by
    rw [psi,show x*(1-x) = (1-(2*x-1)^2)/4 by ring,
      Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 4)]
    rw [show √(4:ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
  unfold area
  simp_rw [h]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_sub
    (fun x : ℝ => √(1-x^2)) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [integral_sqrt_one_sub_sq]
  ring

theorem Factor.cross_int (hp : Factor p) : Integrable (fun x => p x * psi (cdf p x)) := by
  have hm : Continuous (fun x => psi (cdf p x)) := by
    have := hp.cont
    unfold psi
    fun_prop
  apply hp.int.mono' (hp.int.1.mul hm.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hp.pos _)]
  exact mul_le_of_le_one_right (hp.pos _) (psi_le _)

theorem Factor.cross (hp : Factor p) : (∫ x, p x * psi (cdf p x)) = π/8 := by
  have he (a b : ℝ) : (∫ x in a..b, p x * psi (cdf p x)) =
      area (cdf p b) - area (cdf p a) := by
    refine Eq.trans ?_ (area_lip.comp_absolutelyContinuousOnInterval (hp.ac a b)).integral_deriv_eq_sub
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hp.diff a b] with x hx h
    rw [((area_diff _).comp x (hx (uIoc_subset_uIcc h))).deriv,mul_comm]
  have h₀ : Tendsto (fun x : ℝ => cdf p (-x)) atTop (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_neg_atTop_atBot
  have h₁ := (area_lip.continuous.continuousAt.tendsto.comp hp.cdf_top).sub
    (area_lip.continuous.continuousAt.tendsto.comp h₀)
  rw [area_one,show area 0 = 0 by simp [area],sub_zero] at h₁
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral hp.cross_int
    tendsto_neg_atTop_atBot tendsto_id)
  exact h₁.congr fun x => (he (-x) x).symm

def err (p : ℝ → ℝ) (x : ℝ) := p x - psi (cdf p x)

theorem Factor.expand (hp : Factor p) :
    (fun x => (err p x)^2) = fun x => (p x)^2 + cdf p x * (1-cdf p x)
      - 2 * (p x * psi (cdf p x)) := by
  funext x
  rw [err,sub_sq,psi,Real.sq_sqrt (mul_nonneg (hp.cdf_mem x).1
    (sub_nonneg.mpr (hp.cdf_mem x).2))]
  ring

theorem Factor.err_int (hp : Factor p) : Integrable (fun x => (err p x)^2) := by
  rw [hp.expand]
  exact (hp.square.add hp.cdf_int).sub (hp.cross_int.const_mul _)

theorem Factor.deficit (hp : Factor p) :
    cost (acor p) - π = 4 * ∫ x, (err p x)^2 := by
  rw [cost,acor_zero,hp.distance_cdf,hp.expand,
    integral_sub (show Integrable (fun x => p x ^ 2 + cdf p x * (1-cdf p x)) volume from hp.square.add hp.cdf_int) (hp.cross_int.const_mul 2),
    integral_add hp.square hp.cdf_int,integral_const_mul,hp.cross]
  ring

theorem Factor.optimal (hp : Factor p) : π ≤ cost (acor p) := by
  rw [← sub_nonneg,hp.deficit]
  exact mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
