module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Sine

/-! # Stability of the sine extremizer by one-sided monotonicity -/
@[expose] public section
noncomputable section
open Filter MeasureTheory Real Set
open scoped Topology
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line

variable {p : ℝ → ℝ} {t : ℝ}

theorem Factor.shift (hp : Factor p) (c : ℝ) : Factor (fun x => p (x+c)) where
  pos := fun _ => hp.pos _
  int := hp.int.comp_add_right c
  square := hp.square.comp_add_right c
  mass := by rw [integral_add_right_eq_self,hp.mass]
  finite := by
    apply ((hp.finite.comp_add_right c).add ((hp.int.comp_add_right c).const_mul |c|)).mono'
      (continuous_id.abs.aestronglyMeasurable.mul (hp.int.comp_add_right c).1)
    filter_upwards with x
    change |(|x| *p (x+c))| ≤ |x+c| *p (x+c)+|c| *p (x+c)
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (hp.pos _)),← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp.pos _)
    simpa using abs_sub (x+c) c

theorem cdf_shift (p : ℝ → ℝ) (c x : ℝ) :
    cdf (fun y => p (y+c)) x = cdf p (x+c) := by
  rw [cdf,cdf,← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Iic,
    ← integral_add_right_eq_self ((Iic (x+c)).indicator p) c]
  simp only [indicator,mem_Iic,add_le_add_iff_right]

theorem Factor.center (hp : Factor p) :
    ∃ q, Factor q ∧ cdf q (π/2) = 1/2 ∧ acor q = acor p := by
  have h₀ : Tendsto (cdf p) atBot (𝓝 0) := tendsto_integral_Iic_zero tendsto_id
  obtain ⟨a,ha⟩ := (h₀.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  obtain ⟨b,hb⟩ := (hp.cdf_top.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))).exists
  obtain ⟨c,hc⟩ := intermediate_value_univ a b hp.cont
    (show 1/2 ∈ Icc (cdf p a) (cdf p b) from ⟨le_of_lt ha,le_of_lt hb⟩)
  exact ⟨_,hp.shift (c-π/2),by rw [cdf_shift,add_sub_cancel,hc],acor_translate _ _⟩

theorem psi_sign {u v : ℝ}
    (h : u+v ≤ 1) : 0 ≤ (u-v)*(psi u-psi v) := by
  rcases le_total u v with h₁|h₁
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁)
    exact sub_nonpos.mpr (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)] : u*(1-u) ≤ v*(1-v)))
  apply mul_nonneg (sub_nonneg.mpr h₁)
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)] : v*(1-v) ≤ u*(1-u)))

theorem psi_reverse {u v : ℝ} (h : 1 ≤ u+v) : (u-v)*(psi u-psi v) ≤ 0 := by
  rcases le_total u v with h₁|h₁
  · apply mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₁)
    exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)] : v*(1-v) ≤ u*(1-u)))
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h₁)
  exact sub_nonpos.mpr (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h)] : u*(1-u) ≤ v*(1-v)))

def drift (p : ℝ → ℝ) (x : ℝ) := 2 * (cdf p x-cdf sine x) * (p x-sine x)

theorem Factor.drift_integrable (hp : Factor p) (a b : ℝ) :
    IntervalIntegrable (drift p) volume a b :=
  (hp.int.sub sine_factor.int).intervalIntegrable.continuousOn_mul
    (continuous_const.mul (hp.cont.sub sine_factor.cont)).continuousOn

theorem Factor.integral_drift (hp : Factor p) (a b : ℝ) :
    (∫ x in a..b, drift p x) =
      (cdf p b-cdf sine b)^2 - (cdf p a-cdf sine a)^2 := by
  have h := (hp.ac a b).sub (sine_factor.ac a b)
  simp only [sq]
  refine Eq.trans ?_ (h.mul h).integral_deriv_eq_sub
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hp.diff a b,sine_factor.diff a b] with x hx hy hz
  have hd := (hx (uIoc_subset_uIcc hz)).sub (hy (uIoc_subset_uIcc hz))
  rw [(hd.mul hd).deriv]
  simp only [drift,Pi.sub_apply]
  ring

def control (p : ℝ → ℝ) (t x : ℝ) := t + (err p x)^2/t

theorem Factor.control_int (hp : Factor p) (t a b : ℝ) :
    IntervalIntegrable (control p t) volume a b :=
  intervalIntegrable_const.add (hp.err_int.div_const t).intervalIntegrable

theorem Factor.control_bound (hp : Factor p) (ht : 0 < t)
    (hd : cost (acor p) - π ≤ t^2) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π) :
    (∫ x in a..b, control p t x) ≤ (π+1)*t := by
  rw [hp.deficit] at hd
  have hs : (∫ x in a..b, (err p x)^2) ≤ t^2 := by
    rw [intervalIntegral.integral_of_le hab]
    apply (setIntegral_le_integral hp.err_int (Eventually.of_forall (fun _ => sq_nonneg _))).trans
    nlinarith
  unfold control
  rw [intervalIntegral.integral_add intervalIntegrable_const (hp.err_int.div_const t).intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_div]
  have he : (∫ x in a..b, (err p x)^2)/t ≤ t := (div_le_iff₀ ht).mpr (by rwa [← sq])
  nlinarith

theorem err_bound (p : ℝ → ℝ) (ht : 0 < t) (x : ℝ) : |err p x| ≤ control p t x := by
  rw [control,← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [sq_nonneg (t-|err p x|),sq_abs (err p x)]

theorem Factor.drift_control (hp : Factor p) (ht : 0 < t) (x : ℝ) :
    |drift p x - 2 * ((cdf p x-cdf sine x) * (psi (cdf p x)-psi (cdf sine x)))| ≤
      2 * control p t x := by
  have h : |cdf p x-cdf sine x| ≤ 1 := by
    rw [abs_le]
    have h₁ := hp.cdf_mem x
    have h₂ := sine_factor.cdf_mem x
    constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]
  have he : drift p x - 2 * ((cdf p x-cdf sine x) * (psi (cdf p x)-psi (cdf sine x))) =
      2*((cdf p x-cdf sine x)*err p x) := by
    unfold drift err
    rw [← sine_eq]
    ring
  rw [he,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (abs_nonneg _) h).trans (err_bound p ht x)) (by norm_num)

theorem Factor.cdf_stable (hp : Factor p) (ht : 0 < t)
    (hd : cost (acor p)-π ≤ t^2) (hc : cdf p (π/2) = 1/2)
    {x : ℝ} (hx : x ∈ Icc 0 π) : |cdf p x-cdf sine x| ≤ √(2*((π+1)*t)) := by
  have hm : (0:ℝ) ≤ π/2 := by positivity
  have hn : π/2 ≤ π := by linarith [pi_pos]
  rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  rcases le_total x (π/2) with hy|hy
  · have hg : (∫ u in x..π/2, (-2)*control p t u) ≤ ∫ u in x..π/2, drift p u := by
      apply intervalIntegral.integral_mono_on hy ((hp.control_int t _ _).const_mul _)
        (hp.drift_integrable _ _)
      intro u hu
      have hm₁ := hp.cdf_mono hu.2
      have hm₂ := sine_factor.cdf_mono hu.2
      rw [hc] at hm₁
      rw [sine_half] at hm₂
      have hs := psi_sign (show cdf p u + cdf sine u ≤ 1 by linarith)
      linarith only [hs,(abs_le.mp (hp.drift_control ht u)).1]
    rw [intervalIntegral.integral_const_mul,hp.integral_drift,hc,sine_half] at hg
    linarith only [hg,hp.control_bound ht hd hx.1 hy hn]
  have hg : (∫ u in π/2..x, drift p u) ≤ ∫ u in π/2..x, 2*control p t u := by
    apply intervalIntegral.integral_mono_on hy (hp.drift_integrable _ _)
      ((hp.control_int t _ _).const_mul _)
    intro u hu
    have hm₁ := hp.cdf_mono hu.1
    have hm₂ := sine_factor.cdf_mono hu.1
    rw [hc] at hm₁
    rw [sine_half] at hm₂
    have hs := psi_reverse (show 1 ≤ cdf p u + cdf sine u by linarith)
    linarith only [hs,(abs_le.mp (hp.drift_control ht u)).2]
  rw [intervalIntegral.integral_const_mul,hp.integral_drift,hc,sine_half] at hg
  linarith only [hg,hp.control_bound ht hd hm hy hx.2]

theorem psi_dist {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    |psi u-psi v| ≤ √|u-v| := by
  have h₁ : |1-u-v| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]
  have h₂ : |psi u ^ 2-psi v ^ 2| ≤ |u-v| := by
    rw [psi,psi,Real.sq_sqrt (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)),
      Real.sq_sqrt (mul_nonneg hv.1 (sub_nonneg.mpr hv.2)),
      show u*(1-u)-v*(1-v) = (u-v)*(1-u-v) by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₁
  have hp : 0 ≤ psi u := sqrt_nonneg _
  have hq : 0 ≤ psi v := sqrt_nonneg _
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _),sq_abs]
  rcases le_total (psi u) (psi v) with h|h
  · nlinarith [(abs_le.mp h₂).1]
  nlinarith [(abs_le.mp h₂).2]

theorem Factor.tail (hp : Factor p) :
    (∫ x, |p x-sine x|) ≤ 2*∫ x in (0:ℝ)..π, |p x-sine x| := by
  let f (x) := |p x-sine x|
  have hi : Integrable f := (hp.int.sub sine_factor.int).abs
  have hj := (hi.indicator (s := Icc 0 π) measurableSet_Icc).const_mul 2
  have hh : (∫ x, f x) ≤ ∫ x, (p x-sine x)+2*(Icc 0 π).indicator f x := by
    apply integral_mono hi ((hp.int.sub sine_factor.int).add hj)
    intro x
    change |p x-sine x| ≤ (p x-sine x)+2*(Icc 0 π).indicator f x
    by_cases hx : x ∈ Icc 0 π
    · rw [indicator_of_mem hx]
      unfold f
      linarith [neg_le_abs (p x-sine x)]
    rw [indicator_of_notMem hx,sine,indicator_of_notMem hx,sub_zero,abs_of_nonneg (hp.pos x)]
    simp
  rw [integral_add (show Integrable (fun x => p x-sine x) volume from hp.int.sub sine_factor.int) hj,
    integral_sub hp.int sine_factor.int,hp.mass,sine_mass,sub_self,zero_add,
    integral_const_mul,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le] at hh
  exact hh

def modulus (t : ℝ) := 4*((π+1)*t + π*√(√(2*((π+1)*t))))

theorem Factor.stable (hp : Factor p) (ht : 0 < t) (hd : cost (acor p)-π ≤ t^2) :
    (∫ x, |acor p x-acor sine x|) ≤ modulus t := by
  obtain ⟨q,hq,hc,he⟩ := hp.center
  rw [← he] at hd ⊢
  apply (hq.acor_lipschitz sine_factor).trans
  apply (mul_le_mul_of_nonneg_left hq.tail (by norm_num : (0:ℝ) ≤ 2)).trans
  let b := √(√(2*((π+1)*t)))
  have h : (∫ x in (0:ℝ)..π, |q x-sine x|) ≤ ∫ x in (0:ℝ)..π, control q t x+b := by
    apply intervalIntegral.integral_mono_on pi_pos.le (hq.int.sub sine_factor.int).abs.intervalIntegrable
      ((hq.control_int _ _ _).add intervalIntegrable_const)
    intro x hx
    change |q x-sine x| ≤ control q t x+b
    have hh : q x-sine x = err q x + (psi (cdf q x)-psi (cdf sine x)) := by
      rw [err,← sine_eq]
      ring
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add (err_bound _ ht _)
      ((psi_dist (hq.cdf_mem x) (sine_factor.cdf_mem x)).trans
        (Real.sqrt_le_sqrt (hq.cdf_stable ht hd hc hx))))
  rw [intervalIntegral.integral_add (hq.control_int _ _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  unfold modulus
  dsimp [b] at h
  linarith only [h,hq.control_bound ht hd le_rfl pi_pos.le le_rfl]

theorem Factor.acor_trivial (hp : Factor p) :
    (∫ x, |acor p x-acor sine x|) ≤ 2 := by
  have he : (∫ x, |acor p x-acor sine x|) ≤ ∫ x, acor p x+acor sine x := by
    apply integral_mono ((acor_int hp.int).sub (acor_int sine_factor.int)).abs
      ((acor_int hp.int).add (acor_int sine_factor.int))
    intro x
    change |acor p x-acor sine x| ≤ acor p x+acor sine x
    simpa [abs_of_nonneg (acor_positive hp.pos _),abs_of_nonneg (sine_dual.pos x)]
      using abs_sub (acor p x) (acor sine x)
  rw [integral_add (acor_int hp.int) (acor_int sine_factor.int),acor_mass hp.int,
    hp.mass,sine_dual.mass] at he
  norm_num at he
  exact he

theorem Factor.linear (hp : Factor p) (ht : 0 < t) :
    (∫ x, |acor p x-acor sine x|) ≤ modulus t + (2/t^2)*(cost (acor p)-π) := by
  rcases le_total (cost (acor p)-π) (t^2) with h|h
  · exact (hp.stable ht h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sub_nonneg.mpr hp.optimal)))
  have hg : 2 ≤ (2/t^2)*(cost (acor p)-π) := by
    simpa [ht.ne'] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/t^2)
  exact hp.acor_trivial.trans (hg.trans (le_add_of_nonneg_left (by unfold modulus;positivity)))

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line
