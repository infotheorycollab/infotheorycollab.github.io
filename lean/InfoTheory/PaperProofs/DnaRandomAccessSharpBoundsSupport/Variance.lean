import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.FamilyModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Follow-on for Theorem 4. Direct substitution u=t² in the segment and v=k t x
at fixed t absorbs both Jacobians. This keeps the support polynomial visible. -/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Variance
open Real MeasureTheory Filter Topology Finset Classical
open scoped Interval

local notation "pos" => (volume.restrict (Set.Ioi (0:ℝ)))
local notation "seg" => (volume.restrict (Set.Ioc (0:ℝ) 1))

/-- Scale one coordinate along each vertical fiber. No integrability at t=0
is assumed because the segment measure is restricted to (0,1]. -/
lemma rescale (K : ℝ) (hK : 0 < K) (f : ℝ → ℝ → ℝ)
    (hi : Integrable (Function.uncurry f) ((pos).prod seg))
    (hm : Measurable (Function.uncurry f)) :
    let g := fun v t => (K*t)⁻¹ * f ((K*t)⁻¹ * v) t
    Integrable (Function.uncurry g) ((pos).prod seg) ∧
      (∫ x, ∫ t, f x t ∂seg ∂pos) = ∫ v, ∫ t, g v t ∂seg ∂pos := by
  intro g
  have hmeas : Measurable (Function.uncurry g) := by
    have hh : Measurable (fun q : ℝ × ℝ => ((K*q.2)⁻¹*q.1,q.2)) := by fun_prop
    exact (show Measurable (fun q : ℝ × ℝ => (K*q.2)⁻¹) by fun_prop).mul (hm.comp hh)
  have hpos : ∀ᵐ t ∂seg, 0 < t := (ae_restrict_mem measurableSet_Ioc).mono fun _ h => h.1
  have he (t : ℝ) (ht : 0 < t) (h : ℝ → ℝ) :
      (∫ v, (K*t)⁻¹ * h ((K*t)⁻¹ * v) ∂pos) = ∫ x, h x ∂pos := by
    rw [integral_const_mul]
    simpa only [smul_eq_mul, mul_zero] using
      integral_comp_mul_left_Ioi' h 0 (show 0 < (K*t)⁻¹ by positivity)
  have hg : Integrable (Function.uncurry g) ((pos).prod seg) := by
    apply (integrable_prod_iff' hmeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [hi.prod_left_ae,hpos] with t ht ht'
      have h := (integrableOn_Ioi_comp_mul_left_iff (fun x => f x t) 0
        (show 0 < (K*t)⁻¹ by positivity)).2 (by rw [mul_zero]; exact ht)
      exact h.const_mul _
    · apply hi.integral_norm_prod_right.congr
      filter_upwards [hpos] with t ht
      simp only [Function.uncurry, g, norm_mul, Real.norm_of_nonneg
        (show 0 ≤ (K*t)⁻¹ by positivity)]
      exact (he t ht (fun x => ‖f x t‖)).symm
  refine ⟨hg,?_⟩
  rw [integral_integral_swap hi, integral_integral_swap hg]
  apply integral_congr_ae
  filter_upwards [hpos] with t ht
  exact (he t ht (fun x => f x t)).symm

def weight (v t : ℝ) := 2*(1-t^2)*exp (-v*(1/t-t))

def loss (v a t : ℝ) := weight v t * (1/t-a)^2

def floorCost (v : ℝ) := sInf (Set.range (fun a : ℝ => ∫ t, loss v a t ∂seg))

def multiplier (c K v : ℝ) := c/K^3 * (v^2 * exp (-c*v^2/K^2))

def raw (c K : ℝ) (f : ℝ → ℝ) (x t : ℝ) :=
  2*t*(1-t^2)*exp (-K*((1-t^2)*x)) *
    (exp (-(t^2*(c*x^2))) * (f (1-exp (-(t^2*(c*x^2)))) - c*x)^2)

def selector (c K : ℝ) (f : ℝ → ℝ) (v : ℝ) :=
  K/(c*v) * f (1-exp (-c*v^2/K^2))

lemma rescale_id {c K v t : ℝ} (hc : 0 < c) (hK : 0 < K) (hv : 0 < v) (ht : 0 < t)
    (f : ℝ → ℝ) :
    (K*t)⁻¹ * raw c K f ((K*t)⁻¹*v) t =
      c * multiplier c K v * loss v (selector c K f v) t := by
  unfold raw multiplier loss weight selector
  rw [show -K*((1-t^2)*((K*t)⁻¹*v)) = -v*(1/t-t) by field_simp,
    show -(t^2*(c*((K*t)⁻¹*v)^2)) = -c*v^2/K^2 by field_simp]
  field_simp
  ring

lemma loss_nn (v a : ℝ) : ∀ᵐ t ∂seg, 0 ≤ loss v a t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold loss weight
  have h : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht.1.le ht.2)
  positivity

lemma floorCost_le (v a : ℝ) : floorCost v ≤ ∫ t, loss v a t ∂seg := by
  apply csInf_le _ (Set.mem_range_self a)
  refine ⟨0,?_⟩
  rintro _ ⟨b,rfl⟩
  exact integral_nonneg_of_ae (loss_nn v b)

lemma floorCost_nn (v : ℝ) : 0 ≤ floorCost v := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨b,rfl⟩
  exact integral_nonneg_of_ae (loss_nn v b)

lemma variance_rescale {c K : ℝ} (hc : 0 < c) (hK : 0 < K)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hi : Integrable (Function.uncurry (raw c K f)) ((pos).prod seg)) :
    (∫ v, multiplier c K v * floorCost v ∂pos) ≤
      1/c * ∫ x, ∫ t, raw c K f x t ∂seg ∂pos := by
  let g := fun v t => (K*t)⁻¹ * raw c K f ((K*t)⁻¹*v) t
  have hm : Measurable (Function.uncurry (raw c K f)) :=
    (show Continuous (Function.uncurry (raw c K f)) by unfold Function.uncurry raw; fun_prop).measurable
  obtain ⟨hg, he⟩ := rescale K hK _ hi hm
  rw [he, ← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (hg.integral_prod_left.const_mul (1/c)) ?_
  · exact Eventually.of_forall fun v =>
      mul_nonneg (by unfold multiplier; positivity) (floorCost_nn v)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change 0 < v at hv
  have ht : (∫ t, g v t ∂seg) =
      c * multiplier c K v * (∫ t, loss v (selector c K f v) t ∂seg) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact rescale_id hc hK hv ht.1 f
  change _ ≤ 1/c * ∫ t, g v t ∂seg
  rw [ht, ← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ hc.ne', one_mul]
  exact mul_le_mul_of_nonneg_left (floorCost_le v _) (by unfold multiplier; positivity)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
local notation "Space" => Submodule F (Fin k → F)
local notation "Line" => ProjLine F k

omit [DecidableEq F] in
lemma pgf_cont (p : Line → ℝ) : Continuous (deriv (supportPGF p)) := by
  apply ContDiff.continuous_deriv_one
  unfold supportPGF
  fun_prop

lemma raw_bound (p : Line → ℝ) (hp : ∀ L, 0 ≤ p L) (hs : ∑ L, p L ≤ 1)
    (hk : 0 < k) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (∫ t, raw c k (deriv (supportPGF p)) x t ∂seg) ≤
      rankRemainder p (uniformQ F k) x (c*x^2) / x^2 := by
  let y := c*x^2
  let q := uniformQ F k
  let b := segmentRate p q x y
  let g (V : Space) := ∑ W : Space with W ≠ V,
    (x * quotientMass p V W - y * quotientMass q V W)^2
  let H (u : ℝ) := (1-u) * ((k:ℝ) * spanMean (b u) g)
  have ht : Continuous H := by
    have hh : Continuous (fun u => spanMean (b u) g) :=
      continuous_iff_continuousAt.mpr fun u =>
        (spanMean_derivative b _ u (segment_derivative p q x y u) g).continuousAt
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul hh)
  have he : (∫ t in (0:ℝ)..1, H (t^2)*(2*t)) = ∫ u in (0:ℝ)..1, H u := by
    have h := intervalIntegral.integral_comp_mul_deriv
      (a := (0:ℝ)) (b := 1) (f := fun t => t^2) (f' := fun t => 2*t)
      (fun t _ => by simpa using hasDerivAt_pow 2 t)
      (by fun_prop) ht
    change (∫ t in (0:ℝ)..1, H (t^2)*(2*t)) = ∫ u in (0:ℝ)^2..(1:ℝ)^2, H u at h
    rw [zero_pow (by decide : (2:ℕ) ≠ 0), one_pow] at h
    exact h
  have hf := pgf_cont p
  rw [le_div_iff₀ (by positivity : 0 < x^2), ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_mul_const]
  change _ ≤ ∫ u in (0:ℝ)..1, H u
  rw [← he]
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by unfold raw; fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht'
  have ht0 := ht'.1
  have hu : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht0 ht'.2)
  have h := zero_coded_bound p hp hs hk hx.le (show 0 ≤ y by unfold y; positivity)
    (show t^2 ∈ Set.Icc (0:ℝ) 1 from ⟨sq_nonneg _,pow_le_one₀ ht0 ht'.2⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hu)
    (show 0 ≤ 2*t by positivity))
  unfold raw y
  apply le_of_eq
  ring

theorem finite_variance (P : ProjDist F k) (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) :
    let c := 4 / π
    π / 4 + (∫ v, multiplier c k v * floorCost v ∂pos) ≤ Tavg P / (k*r) := by
  intro c
  let p := fun L => r * P.prob L
  let f := deriv (supportPGF p)
  let R := fun x => codeRemainder P r x (c*x^2) / x^2
  have hc : 0 < c := by unfold c; positivity
  have hh := interpolation_main P hk hr hr1
  have hRi : Integrable R pos := by
    by_contra h
    have hl : π^2/(384*exp 1*(k:ℝ)^3) ≤ (1/c) * ∫ x, R x ∂pos := hh.2.2
    rw [integral_undef h,mul_zero] at hl
    exact (not_lt.mpr hl) (by positivity)
  have hp : ∀ L, 0 ≤ p L := fun _ => mul_nonneg hr.le (P.nonneg _)
  have hs : ∑ L, p L ≤ 1 := by simpa [p, ← mul_sum, P.sum_one] using hr1
  have hF : Continuous f := pgf_cont _
  have hx : ∀ᵐ x ∂pos, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hct : Continuous (Function.uncurry (raw c k f)) := by unfold Function.uncurry raw; fun_prop
  have hb : (fun x => ∫ t, raw c k f x t ∂seg) ≤ᵐ[pos] R :=
    hx.mono fun _ h => raw_bound p hp hs hk hc h
  have hnn : ∀ x, ∀ᵐ t ∂seg, 0 ≤ raw c k f x t := by
    intro x
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    have hu : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht0.le ht.2)
    unfold raw
    positivity
  have hi : Integrable (Function.uncurry (raw c k f)) ((pos).prod seg) := by
    apply (integrable_prod_iff hct.aestronglyMeasurable).2
    constructor
    · exact Eventually.of_forall fun x =>
        (show Continuous (raw c k f x) by unfold raw; fun_prop).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
    · apply hRi.mono'
        (hct.aestronglyMeasurable.norm.integral_prod_right' (μ := pos) (ν := seg))
      filter_upwards [hb] with x h
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      apply le_trans _ h
      apply le_of_eq
      exact integral_congr_ae ((hnn x).mono fun t ht => Real.norm_of_nonneg ht)
  apply le_trans _ hh.2.1
  apply add_le_add_right
  exact (variance_rescale hc (by positivity) f hF hi).trans
    (mul_le_mul_of_nonneg_left (integral_mono_ae hi.integral_prod_left hRi hb) (by positivity))


lemma loss_bound {v t : ℝ} (hv : 0 < v) (ht : t ∈ Set.Ioc (0:ℝ) 1) (a : ℝ) :
    loss v a t ≤ 2 * exp v * ((1+|a|) * (2/v))^2 := by
  have h0 := ht.1
  have h1 := ht.2
  have hle : 1 ≤ 1/t := (le_div_iff₀ h0).mpr (by simpa using h1)
  have hx : 1/t ≤ 2/v * exp (v/(2*t)) := by
    have h : v/(2*t) ≤ exp (v/(2*t)) := by linarith [add_one_le_exp (v/(2*t))]
    calc
      _ = 2/v * (v/(2*t)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have hsq : (1/t-a)^2 ≤ ((1+|a|) * (2/v * exp (v/(2*t))))^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hab := abs_sub (1/t) a
    rw [abs_of_pos (show 0 < 1/t by positivity)] at hab
    nlinarith only [hab, hx, mul_le_mul_of_nonneg_right (hle.trans hx) (abs_nonneg a)]
  have hExp : exp (-v*(1/t-t)) ≤ exp (-v/t+v) :=
    exp_le_exp.mpr (by rw [mul_sub, mul_one_div]; nlinarith)
  unfold loss weight
  calc
    _ ≤ 2 * exp (-v/t+v) * ((1+|a|) * (2/v * exp (v/(2*t))))^2 := by
      apply mul_le_mul _ hsq (sq_nonneg _) (by positivity)
      exact mul_le_mul (by nlinarith [sq_nonneg t]) hExp (exp_pos _).le (by norm_num)
    _ = _ := by
      rw [← mul_assoc (1+|a|), mul_pow, ← exp_nat_mul]
      rw [show 2 * exp (-v/t+v) * (((1+|a|)*(2/v))^2 * exp ((↑(2:ℕ):ℝ)*(v/(2*t)))) =
          2 * (exp (-v/t+v)*exp ((↑(2:ℕ):ℝ)*(v/(2*t)))) * ((1+|a|)*(2/v))^2 by ring]
      rw [← exp_add, show -v/t+v+(↑(2:ℕ):ℝ)*(v/(2*t)) = v by norm_num; ring]

lemma loss_integrable {v : ℝ} (hv : 0 < v) (a : ℝ) : Integrable (loss v a) seg := by
  apply (integrableOn_const (μ := volume) (s := Set.Ioc (0:ℝ) 1)
    (C := 2*exp v*((1+|a|)*(2/v))^2) (by simp [Real.volume_Ioc])).mono'
  · exact (show Measurable (loss v a) by unfold loss weight; fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc,loss_nn v a] with t ht hn
  rw [Real.norm_of_nonneg hn]
  exact loss_bound hv ht a

lemma floorCost_antitone : AntitoneOn floorCost (Set.Ioi 0) := by
  intro v hv w hw h
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  apply le_trans (floorCost_le w a)
  apply integral_mono_ae (loss_integrable hw a) (loss_integrable hv a)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 := ht.1
  have ht1 := ht.2
  have hn : 0 ≤ 1-t^2 := sub_nonneg.mpr (pow_le_one₀ ht0.le ht1)
  have hn' : 0 ≤ 1/t-t := sub_nonneg.mpr ((le_div_iff₀ ht0).mpr (by nlinarith))
  unfold loss weight
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg h) hn')) (by positivity)) (sq_nonneg _)

lemma loss_lower {v l r : ℝ} (hv : 0 < v) (a : ℝ)
    (hl : 1/4 ≤ l) (hr : r ≤ 4/5) (hd : 1/20 ≤ r-l)
    (hdist : ∀ t ∈ Set.Ioc l r, 1/4 ≤ (1/t-a)^2) :
    exp (-4*v)/160 ≤ ∫ t, loss v a t ∂seg := by
  have hsub : Set.Ioc l r ⊆ Set.Ioc (0:ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  apply le_trans _ (setIntegral_mono_set (loss_integrable hv a) (loss_nn v a) (show Set.Ioc l r ≤ᵐ[volume] Set.Ioc (0:ℝ) 1 from Eventually.of_forall fun _ hx => hsub hx))
  have hconst : IntegrableOn (fun _ : ℝ => exp (-4*v)/8) (Set.Ioc l r) := integrableOn_const (by simp [Real.volume_Ioc])
  have h : (∫ _ : ℝ in Set.Ioc l r, exp (-4*v)/8) ≤ ∫ t in Set.Ioc l r, loss v a t := by
    apply integral_mono_ae hconst ((loss_integrable hv a).mono_measure (Measure.restrict_mono hsub le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := (hsub ht).1
    have ht1 := le_trans ht.2 hr
    have h1 : 1/t ≤ 4 := (div_le_iff₀ ht0).mpr (by linarith [ht.1])
    have he : exp (-4*v) ≤ exp (-v*(1/t-t)) :=
      exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h1 hv.le])
    unfold loss weight
    calc
      _ = 1/2 * exp (-4*v) * (1/4) := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul (by nlinarith) he (exp_pos _).le (by nlinarith)) (hdist t ht)
        (by norm_num) (mul_nonneg (by nlinarith) (exp_pos _).le)
  apply le_trans _ h
  rw [← intervalIntegral.integral_of_le (show l ≤ r by linarith), intervalIntegral.integral_const,
    smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hd (exp_pos (-4*v)).le]

lemma floorCost_pos {v : ℝ} (hv : 0 < v) : 0 < floorCost v := by
  apply lt_of_lt_of_le (show 0 < exp (-4*v)/160 by positivity)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨a,rfl⟩
  by_cases h : 2 ≤ a
  · apply loss_lower (l := 3/4) (r := 4/5) hv a (by norm_num) (by norm_num) (by norm_num)
    intro t ht
    have hu : 1/t ≤ 3/2 := (div_le_iff₀ (by linarith [ht.1])).mpr (by linarith [ht.1])
    nlinarith
  apply loss_lower (l := 1/4) (r := 1/3) hv a (by norm_num) (by norm_num) (by norm_num)
  intro t ht
  have hu : 3 ≤ 1/t := (le_div_iff₀ (by linarith [ht.1])).mpr (by linarith [ht.2])
  nlinarith

lemma floorCost_meas : AEStronglyMeasurable floorCost pos :=
  (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi floorCost_antitone).aestronglyMeasurable

lemma near_zero {v : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) :
    v^2 * floorCost v ≤ 8 * exp 1 := by
  have h : (∫ t, loss v 0 t ∂seg) ≤ ∫ _ : ℝ, 2*exp v*((1+|(0:ℝ)|)*(2/v))^2 ∂seg := by
    apply integral_mono_ae (loss_integrable hv _) (integrableOn_const (by simp [Real.volume_Ioc]))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact loss_bound hv ht _
  apply le_trans (mul_le_mul_of_nonneg_left ((floorCost_le v 0).trans h) (sq_nonneg _))
  rw [← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_const,
    smul_eq_mul,abs_zero]
  calc
    _ = 8*exp v := by field_simp; ring
    _ ≤ _ := by gcongr

lemma tail_decay {v t : ℝ} (hv : 0 < v) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    loss v 1 t ≤ 2*(6/v)^3 * exp (-(v/2)*(1-t)) := by
  let w := 1/t-t
  have h0 := ht.1
  have h1 := ht.2
  have h2 : 1 ≤ 1/t := (le_div_iff₀ h0).mpr (by simpa using h1)
  have h3 : 1/t-1 ≤ w := by unfold w; linarith
  have h4 : 1-t ≤ w := by unfold w; linarith
  have h5 : 0 ≤ w := by linarith
  have he : w ≤ 6/v * exp (v*w/6) := by
    calc
      _ = 6/v * (v*w/6) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (v*w/6)]) (by positivity)
  have h6 : 1-t^2 ≤ w := by
    rw [show 1-t^2 = t*w by unfold w; field_simp]
    exact mul_le_of_le_one_left h5 h1
  unfold loss weight
  calc
    _ ≤ 2*w*exp (-v*w)*w^2 := by
      apply mul_le_mul _ (pow_le_pow_left₀ (by linarith : 0 ≤ 1/t-1) h3 2) (sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    _ = 2*w^3*exp (-v*w) := by ring
    _ ≤ 2*(6/v*exp (v*w/6))^3*exp (-v*w) := by gcongr
    _ = 2*(6/v)^3 * exp (-(v/2)*w) := by
      rw [mul_pow, ← exp_nat_mul, ← mul_assoc, mul_assoc (2*((6/v)^3)), ← exp_add]
      norm_num; ring_nf; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h4 (by linarith))) (by positivity)

lemma tail_integral {v : ℝ} (hv : 0 < v) :
    v^2 * floorCost v ≤ 864 * (v^2)⁻¹ := by
  let f := fun t => exp (-(v/2)*(1-t))
  have hc : Continuous f := by unfold f; fun_prop
  have hf : (∫ t, f t ∂seg) ≤ 2/v := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
      (f := fun t => -(v/2)*(1-t)) (f' := fun _ => v/2)
      (fun t _ => by
        convert ((hasDerivAt_id' t).const_sub 1).const_mul (-(v/2)) using 1; ring)
      continuousOn_const continuous_exp
    change (∫ t in (0:ℝ)..1, f t * (v/2)) = _ at h
    rw [intervalIntegral.integral_mul_const, integral_exp] at h
    simp at h
    rw [le_div_iff₀ hv]
    linarith [exp_pos (-(v/2))]
  have h : (∫ t, loss v 1 t ∂seg) ≤ ∫ t, 2*(6/v)^3*f t ∂seg := by
    apply integral_mono_ae (loss_integrable hv _)
      ((hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact tail_decay hv ht
  rw [integral_const_mul] at h
  apply le_trans (mul_le_mul_of_nonneg_left ((floorCost_le v 1).trans
    (h.trans (mul_le_mul_of_nonneg_left hf (by positivity)))) (sq_nonneg _))
  apply le_of_eq
  field_simp
  ring

def envelope (v : ℝ) := v^2 * floorCost v

lemma envelope_integrable : Integrable envelope pos := by
  have hm : AEStronglyMeasurable envelope pos :=
    (show Measurable (fun v : ℝ => v^2) by fun_prop).aestronglyMeasurable.mul floorCost_meas
  have hs : Set.Ioi (0:ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext t
    simp
  change IntegrableOn envelope (Set.Ioi 0)
  rw [hs]
  apply IntegrableOn.union
  · apply (integrableOn_const (C := 8 * exp 1) (μ := volume) (s := Set.Ioc (0:ℝ) 1) (by simp [Real.volume_Ioc])).mono'
      (hm.mono_measure (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (floorCost_nn _))).le.trans
      (near_zero hv.1 hv.2)
  · have h : IntegrableOn (fun v : ℝ => (v^2)⁻¹) (Set.Ioi 1) := by
      simpa using integrableOn_Ioi_rpow_of_lt (by norm_num : -(↑(2:ℕ):ℝ) < -1) zero_lt_one
    apply (h.const_mul 864).mono' (hm.mono_measure (Measure.restrict_mono
      (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1)) le_rfl))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (floorCost_nn _))).le.trans
      (tail_integral (zero_lt_one.trans hv))

def damped (c : ℝ) (n : ℕ) (v : ℝ) :=
  exp (-(c*v^2/(n:ℝ)^2)) * envelope v

lemma damped_norm {c : ℝ} (hc : 0 < c) (n : ℕ) (v : ℝ) :
    ‖damped c n v‖ ≤ envelope v := by
  have hv : 0 ≤ envelope v := mul_nonneg (sq_nonneg _) (floorCost_nn _)
  unfold damped
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hv)]
  exact mul_le_of_le_one_left hv (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma damped_integrable {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable (damped c n) pos := by
  apply envelope_integrable.mono' _ (Eventually.of_forall (damped_norm hc n))
  exact (show Measurable (fun v : ℝ => exp (-(c*v^2/(n:ℝ)^2))) by
    fun_prop).aestronglyMeasurable.mul envelope_integrable.aestronglyMeasurable

def scaled (c : ℝ) (n : ℕ) := (n:ℝ)^3 * (∫ v, multiplier c n v * floorCost v ∂pos)

lemma scaled_eq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    scaled c n = c * ∫ v, damped c n v ∂pos := by
  unfold scaled
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  unfold damped multiplier envelope
  rw [neg_mul,neg_div]
  field_simp

theorem strict_variance {n m : ℕ} (hn : 0 < n) (hnm : n < m) {c : ℝ} (hc : 0 < c) :
    scaled c n < scaled c m := by
  rw [scaled_eq hn, scaled_eq (hn.trans hnm)]
  apply mul_lt_mul_of_pos_left _ hc
  rw [← sub_pos, ← integral_sub (damped_integrable hc m) (damped_integrable hc n)]
  have hh : ∀ v : ℝ, 0 < v → 0 < damped c m v - damped c n v := by
    intro v hv
    apply sub_pos.mpr
    exact mul_lt_mul_of_pos_right (thm_allk_exp_mono hc hv hn hnm)
      (mul_pos (sq_pos_of_pos hv) (floorCost_pos hv))
  have hnn : (0:ℝ → ℝ) ≤ᵐ[pos] (fun v => damped c m v - damped c n v) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv => (hh v hv).le
  rw [integral_pos_iff_support_of_nonneg_ae hnn
    ((damped_integrable hc m).sub (damped_integrable hc n))]
  have hs : Set.Ioi (0:ℝ) ⊆ Function.support (fun v => damped c m v - damped c n v) :=
    fun v hv => (hh v hv).ne'
  exact lt_of_lt_of_le (by simp [Measure.restrict_apply measurableSet_Ioi] :
    0 < pos (Set.Ioi (0:ℝ))) (measure_mono hs)

theorem variance_limit {c : ℝ} (hc : 0 < c) :
    Tendsto (scaled c) atTop (𝓝 (c * ∫ v, envelope v ∂pos)) := by
  have hd : Tendsto (fun n : ℕ => ∫ v, damped c n v ∂pos) atTop
      (𝓝 (∫ v, envelope v ∂pos)) := by
    apply tendsto_integral_of_dominated_convergence envelope
      (fun n => (damped_integrable hc n).aestronglyMeasurable) envelope_integrable
      (fun n => Eventually.of_forall (damped_norm hc n))
    filter_upwards with v
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
    have hu : Tendsto (fun n : ℕ => c * v^2 / (n:ℝ)^2) atTop (𝓝 0) := by
      simpa [Function.comp_def,div_eq_mul_inv,inv_pow] using (h.pow 2).const_mul (c*v^2)
    simpa [damped, Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hu.neg).mul_const (envelope v)
  apply (hd.const_mul c).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (scaled_eq hn c).symm

def V (k : ℕ) := ∫ v, multiplier (4/π) k v * floorCost v ∂pos

theorem family_variance {n : ℕ} [NeZero k] (G : Fin n → Fin k → F)
    (hG : fullFamily G) (hn : 0 < n) :
    π / 4 + V k ≤ familyAvg G / k ∧
    familyAvg G / k ≤ (univ.image (familyMean G)).max' (univ_nonempty.image _) / k := by
  have hk := NeZero.pos k
  constructor
  · rw [familyAvg_eq G hG hn hk, ← div_mul_eq_div_div_swap]
    exact finite_variance _ hk (keepRate_pos G hG hn hk) (keepRate_le G)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    let M := (univ.image (familyMean G)).max' (univ_nonempty.image _)
    have h : ∑ i, familyMean G i ≤ ∑ _ : Fin k, M :=
      sum_le_sum fun i hi => le_max' _ _ (mem_image_of_mem _ hi)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change 1 / (k:ℝ) * _ ≤ M
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (show 0 < (k:ℝ) by positivity),mul_comm M]
    exact h

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds.Variance
