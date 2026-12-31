module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

/-! ## Rate -/

/-! ## Involution -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def threshold (e x : ℝ) := x / (1+x)^2 + e*x/(1+x)
def excess (e x : ℝ) := x/(1+x) - threshold e x
def multiplier (e x : ℝ) := threshold e x / e
def contact (e x : ℝ) :=
  Real.log (1+x) + excess e x / e - multiplier e x * Real.log (x / threshold e x)

variable {x y e : ℝ}

theorem reflect (hx : 0 < x) (hy : 0 < y)
    (h : 1/(1+y) - 1/(1+x) = e) :
    1/(1+x) - 1/(1+y) = -e ∧ 1+y = (1+x)/(1+e*(1+x)) := by
  subst e
  refine ⟨by ring, ?_⟩
  have he : 1 + (1/(1+y)-1/(1+x))*(1+x) = (1+x)/(1+y) := by
    field_simp
    ring
  rw [he]
  field_simp

theorem endpoint (hx : 0 < x) (hy : 0 < y)
    (h : 1/(1+y) - 1/(1+x) = e) :
    threshold e x = x / ((1+x)*(1+y)) ∧
    x / threshold e x = (1+x)*(1+y) := by
  have ht : threshold e x = x / ((1+x)*(1+y)) := by
    unfold threshold
    rw [← h]
    field_simp; ring
  exact ⟨ht, by rw [ht]; field_simp⟩

theorem symmetric (hx : 0 < x) (hy : 0 < y) (he : e ≠ 0)
    (h : 1/(1+y) - 1/(1+x) = e) :
    threshold e x - threshold (-e) y = e ∧
    excess e x = excess (-e) y ∧
    multiplier (-e) y - 1/2 = -(multiplier e x - 1/2) ∧
    contact e x + contact (-e) y = 0 := by
  obtain ⟨hp, rp⟩ := endpoint hx hy h
  obtain ⟨hm, rm⟩ := endpoint hy hx (reflect hx hy h).1
  have diff : threshold e x - threshold (-e) y = e := by
    rw [hp, hm, ← h]
    field_simp; ring
  have same : excess e x = excess (-e) y := by
    unfold excess
    rw [hp, hm]
    field_simp; ring
  have hs : multiplier e x + multiplier (-e) y = 1 := by
    unfold multiplier
    rw [div_neg, ← sub_eq_add_neg, ← sub_div, diff, div_self he]
  refine ⟨diff, same, by linarith only [hs], ?_⟩
  unfold contact
  rw [rp, rm, mul_comm (1+y) (1+x), same, div_neg,
    Real.log_mul (by positivity : 1+x ≠ 0) (by positivity : 1+y ≠ 0)]
  linear_combination -(Real.log (1+x) + Real.log (1+y)) * hs

theorem reflect_root (hx : 0 < x) (hy : 0 < y) (he : e ≠ 0)
    (h : 1/(1+y) - 1/(1+x) = e) {K : ℝ → ℝ}
    (oddK : K (-e) = -K e) (root : contact e x = K e) :
    contact (-e) y = K (-e) := by
  linarith only [(symmetric hx hy he h).2.2.2, oddK, root]

/-- One plus the first contact of Theorem 3, continued to negative epsilon. -/
def lower (e : ℝ) := (e + Real.sqrt (4+e^2))/2

/-- Smaller contact value as a function of epsilon, including its value at zero. -/
def K (e : ℝ) := Real.log (lower e) - ((lower e - 1)^2 / lower e) / e

theorem lower_pos (e : ℝ) : 0 < lower e := by
  unfold lower
  have hh := Real.sqrt_nonneg (4+e^2)
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)
  nlinarith

theorem lower_mul (e : ℝ) : lower (-e) * lower e = 1 := by
  unfold lower
  rw [neg_sq]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]

theorem oddK (e : ℝ) : K (-e) = -K e := by
  have hp := lower_pos e
  have hi : lower (-e) = (lower e)⁻¹ :=
    eq_inv_of_mul_eq_one_left (lower_mul e)
  have hc : (lower (-e) - 1)^2 / lower (-e) = (lower e - 1)^2 / lower e := by
    rw [hi]
    field_simp
    ring
  unfold K
  rw [hc, hi, Real.log_inv, div_neg]
  ring

/-- Regularized equation, independent of Lean's convention for division by zero. -/
def balance (e x : ℝ) := e*(Real.log (1+x) - K e) + excess e x -
    threshold e x * Real.log (x / threshold e x)

theorem balance_zero (hx : 0 < x) :
    balance 0 x = threshold 0 x * (x - 2 * Real.log (1+x)) := by
  have h := (endpoint hx hx (show 1/(1+x) - 1/(1+x) = 0 by ring)).2
  unfold balance
  rw [h, Real.log_mul (by positivity) (by positivity)]
  unfold excess threshold
  field_simp
  ring

theorem balance_iff (he : e ≠ 0) : balance e x = 0 ↔ contact e x = K e := by
  have hi : balance e x = e * (contact e x - K e) := by
    unfold balance contact multiplier
    field_simp
    ring
  rw [hi, mul_eq_zero, or_iff_right he, sub_eq_zero]

theorem balance_reflect (hx : 0 < x) (hy : 0 < y)
    (h : 1/(1+y) - 1/(1+x) = e) :
    balance (-e) y = balance e x := by
  obtain ⟨hp, rp⟩ := endpoint hx hy h
  obtain ⟨hm, rm⟩ := endpoint hy hx (reflect hx hy h).1
  unfold balance excess
  rw [oddK, rp, rm, mul_comm (1+y) (1+x),
    Real.log_mul (by positivity) (by positivity), hp, hm, ← h]
  field_simp
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Branch -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- Scalar analytic implicit function theorem with uniqueness on a product neighborhood. -/
theorem branch {H : ℝ → ℝ → ℝ} {a b k : ℝ}
    (ha : AnalyticAt ℝ (fun p : ℝ × ℝ => H p.1 p.2) (a,b))
    (hzero : H a b = 0) (hd : HasDerivAt (H a) k b) (hk : k ≠ 0) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f a ∧ f a = b ∧
    (∀ᶠ e in 𝓝 a, H e (f e) = 0) ∧
    (∀ᶠ p : ℝ × ℝ in 𝓝 (a,b), H p.1 p.2 = 0 → p.2 = f p.1) := by
  let F (p : ℝ × ℝ) := (p.1, H p.1 p.2)
  have hF : AnalyticAt ℝ F (a,b) := analyticAt_fst.prod ha
  have hD := hF.hasStrictFDerivAt.hasFDerivAt
  let D := fderiv ℝ F (a,b)
  have hd1 : ∀ p, (D p).1 = p.1 := fun p =>
    DFunLike.congr_fun (hD.fst.unique hasFDerivAt_fst) p
  have hd2 : D (0,1) = (0,k) := by
    have hh := hD.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b))
    exact hh.unique ((hasDerivAt_const b a).prodMk hd)
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).2
    rintro ⟨x,y⟩ h
    have hx : x = 0 := by simpa [h] using (hd1 (x,y)).symm
    subst x
    rw [show ((0,y) : ℝ × ℝ) = y • ((0,1) : ℝ × ℝ) by simp, map_smul, hd2] at h
    have hy : y = 0 := (mul_eq_zero.mp (show y * k = 0 by simpa using congrArg Prod.snd h)).resolve_right hk
    simp [hy]
  let E := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have he : HasStrictFDerivAt F (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a,b) :=
    hF.hasStrictFDerivAt
  let G := he.toOpenPartialHomeomorph F
  have hp : F (a,b) = (a,0) := by simp [F, hzero]
  have hG : AnalyticAt ℝ G.symm (a,0) := by
    rw [← hp]
    exact G.analyticAt_symm' (i := E) he.mem_toOpenPartialHomeomorph_source hF rfl
  have hi : G.symm (a,0) = (a,b) := by rw [← hp]; exact he.localInverse_apply_image
  have hr : ∀ᶠ p in 𝓝 (a, (0:ℝ)), F (G.symm p) = p := by
    rw [← hp]
    exact he.eventually_right_inverse
  have hline : AnalyticAt ℝ (fun x : ℝ => (x, (0:ℝ))) a :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun e => (G.symm (e,0)).2, analyticAt_snd.comp (hG.comp_of_eq hline rfl), by simp [hi], ?_, ?_⟩
  · filter_upwards [hline.continuousAt.eventually hr] with e he'
    change F (G.symm (e,0)) = (e,0) at he'
    have hh : (G.symm (e,0)).1 = e := congrArg Prod.fst he'
    simpa only [F, hh] using congrArg Prod.snd he'
  · filter_upwards [he.eventually_left_inverse] with p h h'
    change G.symm (p.1, H p.1 p.2) = p at h
    rw [h'] at h
    exact congrArg Prod.snd h.symm

theorem K_smooth (e : ℝ) : K e = Real.log (lower e) - (lower e - 1)/(lower e + 1) := by
  by_cases h : e = 0
  · subst e
    have h1 : lower 0 = 1 := by
      have h := lower_mul 0
      rw [neg_zero] at h
      nlinarith [lower_pos 0]
    simp [K, h1]
  have hp := lower_pos e
  have h1 : (lower e - 1)*(lower e + 1) = e * lower e := by
    unfold lower
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]
  unfold K
  congr 1
  field_simp
  linear_combination (lower e - 1) * h1

theorem lower_analytic (a : ℝ) : AnalyticAt ℝ lower a := by
  have he : ∀ e : ℝ, Real.sqrt (4+e^2) = Real.exp (Real.log (4+e^2)/2) := by
    intro e
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [sq (Real.exp _), ← Real.exp_add, add_halves, Real.exp_log (by positivity)]
  have hx : ∀ x : ℝ, AnalyticAt ℝ Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic
  unfold lower
  simp only [he]
  apply AnalyticAt.div_const
  apply AnalyticAt.add analyticAt_id
  refine (hx _).comp (f := fun y : ℝ => Real.log (4+y^2)/2) ?_
  apply AnalyticAt.div_const
  exact AnalyticAt.log (by fun_prop) (by positivity)

theorem K_analytic (a : ℝ) : AnalyticAt ℝ K a := by
  rw [funext K_smooth]
  have h := lower_analytic a
  have hp := lower_pos a
  exact (h.log hp).sub ((h.sub analyticAt_const).div (h.add analyticAt_const)
    (show lower a + 1 ≠ 0 by positivity))

theorem balance_analytic {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => balance p.1 p.2) (0,x) := by
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (0,x) := analyticAt_snd
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0,x) := analyticAt_fst
  have h := (analyticAt_const (v := (1:ℝ))).add hs
  have ha : 1+x ≠ 0 := by positivity
  have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => threshold p.1 p.2) (0,x) :=
    (hs.div (h.pow 2) (pow_ne_zero 2 ha)).add ((hf.mul hs).div h ha)
  have hp : 0 < threshold 0 x := by simp [threshold]; positivity
  exact (hf.mul (((analyticAt_log (show 0 < 1+x by positivity)).comp_of_eq h rfl).sub ((K_analytic 0).comp_of_eq hf rfl))).add
    ((hs.div h ha).sub ht) |>.sub
      (ht.mul ((analyticAt_log (div_pos hx hp)).comp_of_eq (hs.div ht hp.ne') rfl))

theorem root_gt_one {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) : 1 < x := by
  have hu := (div_lt_iff₀ (by positivity : 0 < x+2)).mp (Real.lt_log_one_add_of_pos hx)
  nlinarith

theorem root_unique : ∃! x : ℝ, 0 < x ∧ x = 2 * Real.log (1+x) := by
  have hc : ContinuousOn (fun x : ℝ => x - 2 * Real.log (1+x)) (Set.Icc 1 8) := by
    refine continuousOn_id.sub (continuousOn_const.mul ((continuousOn_const.add continuousOn_id).log ?_))
    intro x hx
    change 1+x ≠ 0
    linarith [hx.1]
  have hn : (1:ℝ) - 2 * Real.log (1+1) < 0 := by
    have ht := Real.lt_log_one_add_of_pos (by norm_num : (0:ℝ)<1)
    norm_num at ht ⊢
    linarith
  have hp : (0:ℝ) < 8 - 2 * Real.log (1+8) := by
    rw [show (1:ℝ)+8 = 3*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<3) (by norm_num)]
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 8) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le, hp.le⟩)
  have h0 : 0 < x := by linarith [hx.1]
  have hr : x = 2 * Real.log (1+x) := sub_eq_zero.mp h
  refine ⟨x, ⟨h0, hr⟩, ?_⟩
  have lt : ∀ {s t : ℝ}, 0 < s → s = 2 * Real.log (1+s) →
      t = 2 * Real.log (1+t) → s < t → False := by
    intro s t hs h1 h2 hst
    have ht := hs.trans hst
    have hn : (1+t)/(1+s) ≠ 1 := by
      apply ne_of_gt
      exact (one_lt_div (by positivity)).2 (by linarith)
    have hh := Real.log_lt_sub_one_of_pos (by positivity) hn
    rw [Real.log_div (by positivity) (by positivity)] at hh
    have hh' := (lt_div_iff₀ (by positivity : 0 < 1+s)).mp
      (lt_sub_iff_add_lt.mp hh)
    nlinarith [mul_pos (sub_pos.mpr (root_gt_one hs h1)) (sub_pos.mpr hst)]
  rintro y ⟨hy,hr'⟩
  exact le_antisymm (le_of_not_gt (lt h0 hr hr')) (le_of_not_gt (lt hy hr' hr))

theorem balance_deriv {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    HasDerivAt (balance 0) (threshold 0 x * (1 - 2 * (1 / (1+x)))) x := by
  have ht : DifferentiableAt ℝ (threshold 0) x := by
    unfold threshold
    fun_prop (disch := positivity)
  have hd := ht.hasDerivAt.mul ((hasDerivAt_id' x).sub
    ((((hasDerivAt_id' x).const_add 1).log (by positivity)).const_mul 2))
  change HasDerivAt _ (_ * (x - 2 * Real.log (1+x)) + threshold 0 x * (1 - 2 * (1/(1+x)))) x at hd
  rw [← hr, sub_self, mul_zero, zero_add] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy using balance_zero hy

/-- Local analytic matching of the two contacts, including uniqueness and reflection.
The multiplier has a pole, so its antisymmetry is asserted only off zero. -/
theorem local_reflection {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = x ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (0,x), balance p.1 p.2 = 0 → p.2 = f p.1) ∧
      (∀ᶠ e in 𝓝 (0:ℝ), 0 < f e ∧ balance e (f e) = 0 ∧
        1/(1+f (-e)) - 1/(1+f e) = e ∧
        (e ≠ 0 → contact e (f e) = K e ∧
          multiplier (-e) (f (-e)) - 1/2 = -(multiplier e (f e) - 1/2))) := by
  have h0 : balance 0 x = 0 := by rw [balance_zero hx, ← hr, sub_self, mul_zero]
  have ht : 0 < threshold 0 x := by simp [threshold]; positivity
  have hk : 0 < 1 - 2 * (1 / (1+x)) := by
    rw [sub_pos, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith [root_gt_one hx hr]
  obtain ⟨f,hf,hf0,hz,hu⟩ := branch (H := balance) (balance_analytic hx)
    h0 (balance_deriv hx hr) (mul_pos ht hk).ne'
  refine ⟨f,hf,hf0,hu,?_⟩
  let g (e : ℝ) := (1+f e)/(1+e*(1+f e)) - 1
  have hf' := hf.continuousAt
  have hg : ContinuousAt g 0 := by
    unfold g
    fun_prop (disch := simp)
  have hg0 : g 0 = x := by simp [g, hf0]
  have hpair : Tendsto (fun e : ℝ => (-e, g e)) (𝓝 0) (𝓝 (0,x)) := by
    simpa only [neg_zero, hg0, id_eq] using (tendsto_id.neg.prodMk_nhds hg :
      Tendsto (fun e : ℝ => (-e, g e)) (𝓝 0) (𝓝 (-(0:ℝ),g 0)))
  filter_upwards [hz, hpair.eventually hu,
    hf'.eventually (lt_mem_nhds (show 0 < f 0 by rwa [hf0])),
    hg.eventually (lt_mem_nhds (show 0 < g 0 by rwa [hg0]))] with e he huniq hp hq
  have hr' : 1/(1+g e) - 1/(1+f e) = e := by
    have hd : 1+e*(1+f e) ≠ 0 := by
      intro hc
      norm_num [g, hc] at hq
    change 0 < f e at hp
    rw [show 1+g e = (1+f e)/(1+e*(1+f e)) by unfold g; ring]
    field_simp
    ring
  have heq : g e = f (-e) := huniq ((balance_reflect hp hq hr').trans he)
  rw [heq] at hr'
  refine ⟨hp,he,hr', fun hne => ⟨(balance_iff hne).mp he, ?_⟩⟩
  exact (symmetric hp (heq ▸ hq) hne hr').2.2.1

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Rate -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- Cost c of the smaller atom. -/
def cost (e : ℝ) := (lower e - 1)^2 / lower e

theorem cost_neg (e : ℝ) : cost (-e) = cost e := by
  have hp := lower_pos e
  have hi : lower (-e) = (lower e)⁻¹ :=
    eq_inv_of_mul_eq_one_left (lower_mul e)
  unfold cost
  rw [hi]
  field_simp
  ring

theorem cost_eq (e : ℝ) : cost e = e^2 / (2 + Real.sqrt (4+e^2)) := by
  have hh := Real.sqrt_nonneg (4+e^2)
  have hp := lower_pos e
  have hi : lower e - e = lower (-e) := by unfold lower; rw [neg_sq]; ring
  have hj : 2*lower e - e = Real.sqrt (4+e^2) := by unfold lower; ring
  have hm : (lower e - e)*lower e = 1 := by rw [hi, lower_mul]
  have h : cost e = Real.sqrt (4+e^2) - 2 := by
    unfold cost
    rw [← hj]
    field_simp
    nlinarith
  rw [h, eq_div_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]

/-- Two-atom rate L, measured in nats with factor two. -/
def rate (e x : ℝ) :=
  cost e / (cost e + excess e x) * Real.log (x / threshold e x)

/-- The removable quotient L / epsilon squared. -/
def slope (e x : ℝ) :=
  (1 / (2 + Real.sqrt (4+e^2))) / (cost e + excess e x) * Real.log (x / threshold e x)

theorem rate_eq (e x : ℝ) : rate e x = e^2 * slope e x := by
  unfold rate slope
  rw [cost_eq]
  ring

theorem slope_reflect {e x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : e ≠ 0)
    (h : 1/(1+y) - 1/(1+x) = e) : slope (-e) y = slope e x := by
  unfold slope
  rw [cost_neg, neg_sq, ← (symmetric hx hy he h).2.1,
    (endpoint hx hy h).2, (endpoint hy hx (reflect hx hy h).1).2, mul_comm (1+x) (1+y)]

theorem slope_zero {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    slope 0 x = 1 / (4 * threshold 0 x) := by
  unfold slope
  rw [cost_eq, (endpoint hx hx (by ring : 1/(1+x) - 1/(1+x) = 0)).2,
    Real.log_mul (by positivity) (by positivity),
    show Real.log (1+x) + Real.log (1+x) = x by linarith]
  unfold excess threshold
  norm_num
  rw [show Real.sqrt 4 = 2 by exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  have hh : x/(1+x) - x/(1+x)^2 = x^2/(1+x)^2 := by field_simp; ring
  rw [hh]
  field_simp; norm_num

theorem sqrt_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have he : Real.sqrt =ᶠ[𝓝 x] (fun y => Real.exp (Real.log y / 2)) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [sq, ← Real.exp_add, add_halves, Real.exp_log hy]
  have hh : ∀ y : ℝ, AnalyticAt ℝ Real.exp y := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_analytic
  exact ((hh _).comp ((analyticAt_log hx).div_const (c := (2:ℝ)))).congr he.symm

theorem slope_analytic {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => slope p.1 p.2) (0,x) := by
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (0,x) := analyticAt_snd
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (0,x) := analyticAt_fst
  have h := (analyticAt_const (v := (1:ℝ))).add hs
  have ha : 1+x ≠ 0 := by positivity
  have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => threshold p.1 p.2) (0,x) :=
    (hs.div (h.pow 2) (pow_ne_zero 2 ha)).add ((hf.mul hs).div h ha)
  have hp : 0 < threshold 0 x := by simp [threshold]; positivity
  have hden : 0 < cost 0 + excess 0 x := by
    rw [cost_eq]
    simp [excess, threshold]
    field_simp
    nlinarith
  have hl := (lower_analytic 0).comp_of_eq hf rfl
  have hc : AnalyticAt ℝ (fun p : ℝ × ℝ => cost p.1) (0,x) :=
    ((hl.sub analyticAt_const).pow 2).div hl (lower_pos 0).ne'
  have hr : AnalyticAt ℝ (fun p : ℝ × ℝ => Real.sqrt (4+p.1^2)) (0,x) :=
    (sqrt_analytic (by positivity : 0 < 4+(0:ℝ)^2)).comp_of_eq (analyticAt_const.add (hf.pow 2)) rfl
  exact ((analyticAt_const.div (analyticAt_const.add hr)
      (show 2 + Real.sqrt (4+(0:ℝ)^2) ≠ 0 by positivity)).div
      (hc.add ((hs.div h ha).sub ht)) hden.ne').mul ((analyticAt_log (div_pos hx hp)).comp_of_eq (hs.div ht hp.ne') rfl)

/-- Local odd analytic inversion without differentiating a Laurent series. -/
theorem inverse_odd {S : ℝ → ℝ} (hs : AnalyticAt ℝ S 0) (h0 : 0 < S 0)
    (heven : ∀ᶠ e in 𝓝 (0:ℝ), S (-e) = S e) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), g (-s) = -g s ∧ g s * Real.sqrt (S (g s)) = s ∧
        (0 < s → 0 < g s)) := by
  let F (s e : ℝ) := e * Real.sqrt (S e) - s
  have hr := (sqrt_analytic h0).comp hs
  have hF : AnalyticAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (0,0) :=
    (analyticAt_snd.mul (hr.comp_of_eq analyticAt_snd rfl)).sub analyticAt_fst
  have hd : HasDerivAt (F 0) (Real.sqrt (S 0)) 0 := by
    simpa [F, Function.comp_def] using
      (((hasDerivAt_id' (0:ℝ)).mul hr.differentiableAt.hasDerivAt).sub_const 0)
  obtain ⟨g,hg,hg0,hz,hu⟩ := branch (H := F) hF (by simp [F]) hd (Real.sqrt_pos.2 h0).ne'
  refine ⟨g,hg,hg0,?_⟩
  have hpair : Tendsto (fun s : ℝ => (-s, -g s)) (𝓝 0) (𝓝 (0,0)) := by
    simpa [hg0] using (tendsto_id.neg.prodMk_nhds hg.continuousAt.neg :
      Tendsto (fun s : ℝ => (-s, -g s)) (𝓝 0) (𝓝 (-(0:ℝ),-g 0)))
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  filter_upwards [hz, hpair.eventually hu, hgt.eventually heven] with s he huniq hsymm
  have hc : g s * Real.sqrt (S (g s)) = s := sub_eq_zero.mp he
  refine ⟨(huniq ?_).symm,hc, fun hp => ?_⟩
  · simp [F, hsymm, hc]
  · by_contra! h
    exact hp.not_ge (hc ▸ mul_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _))

/-- Shifted value of the two-atom candidate, written without division by epsilon. -/
def shifted (e x : ℝ) := K e + (threshold e x - e/2) * e * slope e x

theorem shifted_odd {e x y : ℝ} (hx : 0 < x) (hy : 0 < y) (he : e ≠ 0)
    (h : 1/(1+y) - 1/(1+x) = e) : shifted (-e) y = -shifted e x := by
  unfold shifted
  rw [oddK, slope_reflect hx hy he h, show threshold (-e) y = threshold e x - e by
    linarith only [(symmetric hx hy he h).1]]
  ring

def candidate (e x : ℝ) :=
  let w := cost e / (cost e + excess e x)
  (1-w) * Real.log (lower e) + w * Real.log (1+x) - rate e x

theorem shifted_eq {e x : ℝ} (he : e ≠ 0) (hz : balance e x = 0)
    (hd : cost e + excess e x ≠ 0) :
    shifted e x = candidate e x + rate e x / 2 := by
  have h1 : Real.log (lower e) = K e + cost e / e := by unfold K cost; ring
  have h2 : Real.log (1+x) = K e - excess e x / e +
      threshold e x / e * Real.log (x / threshold e x) := by
    have hc := (balance_iff he).mp hz
    unfold contact multiplier at hc
    linarith
  have hi : shifted e x = K e + (threshold e x / e - 1/2) * rate e x := by
    rw [rate_eq]
    unfold shifted
    field_simp
  rw [hi]
  unfold candidate rate
  rw [h1,h2]
  field_simp
  ring

theorem candidate_analytic {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    ∃ f g A : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ f 0 = x ∧
      AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ AnalyticAt ℝ A 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), A (-s) = -A s ∧ (0 < s →
        0 < g s ∧ 0 < f (g s) ∧ balance (g s) (f (g s)) = 0 ∧
        rate (g s) (f (g s)) = s^2 ∧
        A s = candidate (g s) (f (g s)) + s^2 / 2)) := by
  obtain ⟨f,hf,hf0,_,he⟩ := local_reflection hx hr
  let S (e : ℝ) := slope e (f e)
  have hS : AnalyticAt ℝ S 0 := by
    have hh := slope_analytic hx
    rw [← hf0] at hh
    exact hh.comp_of_eq (analyticAt_id.prod hf) rfl
  have hS0 : 0 < S 0 := by
    unfold S
    rw [hf0, slope_zero hx hr]
    have ht : 0 < threshold 0 x := by simp [threshold]; positivity
    positivity
  have hn : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0)).neg
  have hsymm : ∀ᶠ e in 𝓝 (0:ℝ), S (-e) = S e := by
    filter_upwards [he, hn.eventually he] with e h h'
    by_cases h0 : e = 0
    · simp [h0]
    exact slope_reflect h.1 h'.1 h0 h.2.2.1
  obtain ⟨g,hg,hg0,hgi⟩ := inverse_odd hS hS0 hsymm
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  have ht : AnalyticAt ℝ (fun e => threshold e (f e)) 0 := by
    have ha : 1 + f 0 ≠ 0 := by rw [hf0]; positivity
    have h := (analyticAt_const (v := (1:ℝ))).add hf
    exact (hf.div (h.pow 2) (pow_ne_zero 2 ha)).add ((analyticAt_id.mul hf).div h ha)
  have hu : AnalyticAt ℝ (fun e => shifted e (f e)) 0 :=
    (K_analytic 0).add (((ht.sub (analyticAt_id.div_const (c := (2:ℝ)))).mul analyticAt_id).mul hS)
  refine ⟨f,g,fun s => shifted (g s) (f (g s)),hf,hf0,hg,hg0,?_,?_⟩
  · exact hu.comp_of_eq hg hg0
  filter_upwards [hgi, hgt.eventually he, hgt.eventually (hn.eventually he),
    hgt.eventually (hS.continuousAt.eventually (lt_mem_nhds hS0))] with s h h₁ h₂ hp
  constructor
  · rw [h.1]
    by_cases h0 : g s = 0
    · rw [h0, neg_zero]
      unfold shifted
      have hK := oddK 0
      rw [neg_zero] at hK
      simp [show K 0 = 0 by linarith]
    exact shifted_odd h₁.1 h₂.1 h0 h₁.2.2.1
  intro hs
  have hrate : rate (g s) (f (g s)) = s^2 := by
    rw [rate_eq, ← show (g s)^2 * S (g s) = s^2 by
      rw [← Real.sq_sqrt hp.le, ← mul_pow, h.2.1]]
  have hd : cost (g s) + excess (g s) (f (g s)) ≠ 0 := by
    intro hc
    simp [rate, hc] at hrate
    exact (pow_ne_zero 2 hs.ne') hrate.symm
  exact ⟨h.2.2 hs,h₁.1,h₁.2.1,hrate, by
    rw [shifted_eq (h.2.2 hs).ne' h₁.2.1 hd, hrate]⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Global -/

/-! ## Support -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- The active part of epsilon times the Lagrangian. -/
def active (e t y : ℝ) :=
  e * Real.log (1+y) + (y/(1+y) - t) - t * Real.log (y/t)

theorem active_deriv {e t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    HasDerivAt (active e t) ((threshold e y - t)/y) y := by
  have hd := hasDerivAt_id' y
  have hp : 1+y ≠ 0 := by positivity
  have hh := (((hd.const_add 1).log hp).const_mul e).add
    ((hd.div (hd.const_add 1) hp).sub_const t)
  have h := hh.sub (((hd.div_const t).log (div_pos hy ht).ne').const_mul t)
  convert h using 1
  · rfl
  unfold threshold
  field_simp
  ring

theorem active_max {x t e y : ℝ} (hx : 0 < x) (ht : 0 < t) (he : e < t)
    (heq : t = threshold e x) (hbig : t < (t-e)*x*x) (hy : t ≤ y) :
    active e t y ≤ max (active e t t) (active e t x) := by
  let d (u : ℝ) := (threshold e u - t)/u
  have slope_eq (u : ℝ) (hu : 0 < u) :
      d u = (x-u)*((t-e)*x*u-t)/(x*u*(1+u)^2) := by
    unfold d
    rw [heq]
    unfold threshold
    field_simp
    ring
  have mvt (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      ∃ u ∈ Set.Ioo a b, active e t b - active e t a = d u * (b-a) := by
    obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope (active e t) d hab
      (fun u hu => (active_deriv ht (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => active_deriv ht (ha.trans hu.1))
    exact ⟨u, hu, ((eq_div_iff (sub_pos.mpr hab).ne').mp h).symm⟩
  have hcoef : 0 < (t-e)*x := mul_pos (sub_pos.mpr he) hx
  have hyp := ht.trans_le hy
  rcases lt_trichotomy y x with h|h|h
  · by_cases hh : (t-e)*x*y ≤ t
    · apply le_max_of_le_left
      rcases hy.eq_or_lt with h'|h'
      · exact h' ▸ le_rfl
      obtain ⟨u,hu,hd⟩ := mvt t y ht h'
      have hp := ht.trans hu.1
      rw [slope_eq u hp] at hd
      apply sub_nonpos.mp
      rw [hd]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hu.2.trans h).le)
          (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hu.2.le hcoef.le).trans hh)))
          (by positivity)) (sub_nonneg.mpr hy)
    · apply le_max_of_le_right
      obtain ⟨u,hu,hd⟩ := mvt y x hyp h
      have hp := hyp.trans hu.1
      rw [slope_eq u hp] at hd
      apply sub_nonneg.mp
      rw [hd]
      have h1 := sub_pos.mpr hu.2
      have h2 := sub_pos.mpr ((lt_of_not_ge hh).trans (mul_lt_mul_of_pos_left hu.1 hcoef))
      have h3 := sub_pos.mpr h
      positivity
  · rw [h]
    exact le_max_right _ _
  · apply le_max_of_le_right
    obtain ⟨u,hu,hd⟩ := mvt x y hx h
    have hp := hx.trans hu.1
    rw [slope_eq u hp] at hd
    apply sub_nonpos.mp
    rw [hd]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hu.1.le)
        (sub_nonneg.mpr (hbig.trans (mul_lt_mul_of_pos_left hu.1 hcoef)).le))
        (by positivity)) (sub_nonneg.mpr h.le)

theorem active_move {t s y e : ℝ} (ht : 0 < t) (hs : 0 < s) (hy : 0 < y) :
    e * Real.log (1+y) + (y/(1+y)-s) - t * Real.log (y/s) ≤ active e t y := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hs ht)
  rw [Real.log_div hs.ne' ht.ne'] at hh
  have hh' := (le_div_iff₀ ht).mp (le_sub_iff_add_le.mp hh)
  unfold active
  rw [Real.log_div hy.ne' hs.ne', Real.log_div hy.ne' ht.ne']
  linarith

theorem inactive_bound {e y : ℝ} (h : 0 ≤ e) (hy : 0 ≤ y) :
    e * Real.log (1+y) + (y/(1+y)-y) ≤ e * K e := by
  have hl := lower_pos e
  have he : (lower e - e)*lower e = 1 := by
    rw [show lower e - e = lower (-e) by unfold lower; rw [neg_sq]; ring, lower_mul]
  have ha := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1+y by positivity) hl)
  rw [Real.log_div (by positivity) hl.ne'] at ha
  have hc : e * K e = e * Real.log (lower e) - (lower e - 1)^2 / lower e := by
    by_cases h : e = 0
    · subst e
      have h1 : lower 0 = 1 := by nlinarith
      simp [h1]
    unfold K
    field_simp
  rw [hc]
  have h3 : Real.log (1+y) - Real.log (lower e) ≤ (1+y)/(lower e) - 1 := ha
  have h4 := mul_le_mul_of_nonneg_left h3 h
  have h5 : e * ((1+y)/lower e - 1) + (y/(1+y)-y) +
      (lower e - 1)^2 / lower e = -(1+y-lower e)^2/((1+y)*lower e^2) := by
    field_simp
    linear_combination -(1+y)*(1+y-lower e)*he
  have h6 : -(1+y-lower e)^2/((1+y)*lower e^2) ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  linarith

theorem contact_support {x t e y s : ℝ} (he0 : 0 ≤ e) (hx : 0 < x) (ht : 0 < t) (he : e < t)
    (heq : t = threshold e x) (hbig : t < (t-e)*x*x) (hz : balance e x = 0)
    (hs : 0 < s) (hy : s ≤ y) :
    e * Real.log (1+y) + (y/(1+y)-s) - t * Real.log (y/s) ≤ e * K e := by
  have hbound (u : ℝ) (hu : 0 < u) : active e u u ≤ e * K e := by
    simpa [active, div_self hu.ne'] using inactive_bound he0 hu.le
  rcases le_total t y with h|h
  · apply (active_move ht hs (hs.trans_le hy)).trans
    apply (active_max hx ht he heq hbig h).trans
    apply max_le (hbound t ht)
    unfold active
    rw [heq]
    unfold balance excess at hz
    linarith
  · have hpos := hs.trans_le hy
    have hlog := Real.log_le_sub_one_of_pos (div_pos hs hpos)
    rw [Real.log_div hs.ne' hpos.ne'] at hlog
    have hu := (le_div_iff₀ hpos).mp (le_sub_iff_add_le.mp hlog)
    have hn := Real.log_nonneg (show 1 ≤ y/s by exact (one_le_div hs).mpr hy)
    rw [Real.log_div hpos.ne' hs.ne'] at hn
    rw [Real.log_div hpos.ne' hs.ne']
    nlinarith [inactive_bound he0 hpos.le, mul_nonneg (sub_nonneg.mpr h) hn]

theorem psi_bound {x y t : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x))
    (ht : 0 < t) (hy : t ≤ y) :
    y/(1+y) - t ≤ threshold 0 x * Real.log (y/t) := by
  have h0 : balance 0 x = 0 := by rw [balance_zero hx, ← hr, sub_self, mul_zero]
  have ht0 : 0 < threshold 0 x := by simp [threshold]; positivity
  have hbig : threshold 0 x < (threshold 0 x - 0)*x*x := by
    rw [sub_zero, mul_assoc]
    exact lt_mul_of_one_lt_right ht0 (one_lt_mul_of_lt_of_le (root_gt_one hx hr) (root_gt_one hx hr).le)
  have h := contact_support le_rfl hx ht0 ht0 rfl hbig h0 ht hy
  simpa [sub_nonpos] using h

/-- The rate of an atom, with the inactive case explicitly including zero. -/
def atomRate (s y : ℝ) := if y ≤ s then 0 else Real.log (y/s)

def slack (s y : ℝ) := y/(1+y) - min y s

/-- Set of all objective values in nats, after subtracting L. Fin n indexes a
finite law with arbitrary real weights. No limit or closure operation is used. -/
def values (L : ℝ) : Set ℝ := {v | ∃ (n : ℕ) (s : ℝ) (w y : Fin n → ℝ),
  0 < s ∧ s < 1 ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, w i) = 1 ∧
  (∑ i, w i * slack s (y i)) = 0 ∧ (∑ i, w i * atomRate s (y i)) = L ∧
  (∑ i, w i * Real.log (1+y i)) - L = v}

theorem support {x t e v L : ℝ} (he0 : 0 ≤ e) (hx : 0 < x) (ht : 0 < t) (he : e < t)
    (heq : t = threshold e x) (hbig : t < (t-e)*x*x) (hz : balance e x = 0)
    (hv : v ∈ values L) : e * (v + L) - t * L ≤ e * K e := by
  obtain ⟨n,s,w,y,hs,_,hw,hy,hw1,hh,hr,hv⟩ := hv
  have hb (i : Fin n) :
      e * (w i * Real.log (1+y i)) + w i * slack s (y i) -
      t * (w i * atomRate s (y i)) ≤ w i * (e * K e) := by
    have ha : e * Real.log (1+y i) + slack s (y i) - t * atomRate s (y i) ≤ e * K e := by
      by_cases h : y i ≤ s
      · simpa only [slack, min_eq_left h, atomRate, ite_eq_left h, mul_zero, sub_zero]
          using inactive_bound he0 (hy i)
      · simpa only [slack, min_eq_right (le_of_not_ge h), atomRate, ite_eq_right h]
          using contact_support he0 hx ht he heq hbig hz hs (le_of_not_ge h)
    convert mul_le_mul_of_nonneg_left ha (hw i) using 1
    ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, hw1, one_mul, hh, add_zero, hr,
    sub_eq_iff_eq_add.mp hv] at h
  exact h

/-- Strict conditions selecting the upper stationary contact and two positive masses. -/
structure Interior (e x : ℝ) : Prop where
  epsilon : 0 < e
  upper : 0 < x
  larger : e < threshold e x
  below : lower e - 1 < threshold e x
  mass : 0 < excess e x
  right : threshold e x < (threshold e x-e)*x*x

theorem lower_gt {e : ℝ} (he : 0 < e) : 1 < lower e := by
  unfold lower
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2), Real.sqrt_nonneg (4+e^2)]

theorem cost_pos {e : ℝ} (he : 0 < e) : 0 < cost e := by
  rw [cost_eq]
  positivity

theorem candidate_mem {x e : ℝ} (h : Interior e x) :
    candidate e x ∈ values (rate e x) := by
  let t := threshold e x
  let w := cost e / (cost e + excess e x)
  have hc := cost_pos h.epsilon
  have hm := h.mass
  have hx := h.upper
  have hl := lower_gt h.epsilon
  have ht : 0 < t := h.epsilon.trans h.larger
  have hy : t < x/(1+x) := sub_pos.mp hm
  have ht1 := hy.trans ((div_lt_one (by positivity)).2 (by linarith))
  have htx := hy.trans (div_lt_self hx (by linarith))
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hlow : slack t (lower e - 1) = -cost e := by
    unfold slack cost
    rw [min_eq_left h.below.le, show 1+(lower e-1) = lower e by ring]
    field_simp
    ring
  have hhigh : slack t x = excess e x := by
    unfold slack
    rw [min_eq_right htx.le]
    rfl
  refine ⟨2, t, (fun i => if i = 0 then 1-w else w), (fun i => if i = 0 then lower e-1 else x), ht, ht1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hw.le, hw1.le]
  · intro i
    fin_cases i <;> simp [hl.le, hx.le]
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two, hlow, hhigh]
    unfold w
    field_simp
    ring
  · simp [Fin.sum_univ_two, atomRate, h.below.le, not_le.mpr htx, rate, w, t]
  · simp [Fin.sum_univ_two, candidate, w]

theorem candidate_max {x e : ℝ} (h : Interior e x) (hz : balance e x = 0) :
    IsGreatest (values (rate e x)) (candidate e x) := by
  refine ⟨candidate_mem h, ?_⟩
  intro v hv
  have he := h.epsilon
  have hs := support he.le h.upper (he.trans h.larger) h.larger rfl h.right hz hv
  have hd := add_pos (cost_pos he) h.mass
  have hc := shifted_eq he.ne' hz hd.ne'
  unfold shifted at hc
  rw [rate_eq] at hc hs
  apply le_of_mul_le_mul_left _ he
  nlinarith only [hs, congrArg (fun a : ℝ => e * a) hc]

theorem eventually_interior {x : ℝ} (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,x), 0 < p.1 → Interior p.1 p.2 := by
  let a : ℝ × ℝ := (0,x)
  let t (p : ℝ × ℝ) := threshold p.1 p.2
  have hl : lower 0 = 1 := by
    have h := lower_mul 0
    rw [neg_zero] at h
    nlinarith [lower_pos 0]
  have hd : 1 + a.2 ≠ 0 := by change 1+x ≠ 0; positivity
  have ht : ContinuousAt t a := by
    unfold t threshold
    fun_prop (disch := first | exact hd | exact pow_ne_zero 2 hd)
  have h₁ : 0 < t a := by simp [a, t, threshold]; positivity
  have h₂ : t a < (t a - a.1)*a.2*a.2 := by
    change t a < (t a - 0)*x*x
    rw [sub_zero, mul_assoc]
    exact lt_mul_of_one_lt_right h₁ (one_lt_mul_of_lt_of_le (root_gt_one hx hr) (root_gt_one hx hr).le)
  have h₃ : 0 < excess 0 x := by
    unfold excess threshold
    field_simp
    nlinarith
  have hm : ContinuousAt (fun p : ℝ × ℝ => excess p.1 p.2) a :=
    (continuousAt_snd.div (continuousAt_const.add continuousAt_snd) hd).sub ht
  have hb : ContinuousAt (fun p : ℝ × ℝ => lower p.1 - 1) a :=
    ((lower_analytic a.1).continuousAt.comp continuousAt_fst).sub continuousAt_const
  have hlow : lower a.1 - 1 < t a := by change lower 0 - 1 < t a; simpa [hl]
  have ha : a.1 < t a := h₁
  filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hx),
      continuousAt_fst.eventually_lt ht ha, hb.eventually_lt ht hlow,
      hm.eventually (lt_mem_nhds h₃), ht.eventually_lt
        (((ht.sub continuousAt_fst).mul continuousAt_snd).mul continuousAt_snd) h₂]
    with p hp hq hu hv hw he
  exact ⟨he,hp,hq,hu,hv,hw⟩

/-- Odd real-analyticity of the actual variational optimum for small rates.
The signed argument is the square root of L. No coding theorem is assumed. -/
theorem variational_odd :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), A (-s) = -A s ∧
        (0 < s → IsGreatest (values (s^2)) (A s - s^2/2) ∧
          ∃ e x : ℝ, Interior e x ∧ balance e x = 0 ∧ rate e x = s^2 ∧
          candidate e x = A s - s^2/2) := by
  obtain ⟨x,⟨hx,hr⟩,_⟩ := root_unique
  obtain ⟨f,g,A,hf,hf0,hg,hg0,hA,he⟩ := candidate_analytic hx hr
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  have hft : Tendsto f (𝓝 0) (𝓝 x) := by simpa [hf0] using hf.continuousAt.tendsto
  refine ⟨A,hA,?_⟩
  filter_upwards [he,(hgt.prodMk_nhds (hft.comp hgt)).eventually (eventually_interior hx hr)]
    with s hs hi
  refine ⟨hs.1, fun hp => ?_⟩
  obtain ⟨hg',_,hb,hrt,hc⟩ := hs.2 hp
  have h : Interior (g s) (f (g s)) := hi hg'
  have hm := candidate_max h hb
  rw [hrt, show candidate (g s) (f (g s)) = A s - s^2/2 by linarith] at hm
  exact ⟨hm,g s,f (g s),h,hb,hrt,by linarith⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Global -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- The active stationarity equation, solved for epsilon at fixed multiplier m. -/
def eps (m x : ℝ) := x / ((1+x) * (m+(m-1)*x))

def gap (m x : ℝ) := balance (eps m x) x

theorem eps_positive {m x : ℝ} (hm : 1 < m) (hx : 0 < x) : 0 < eps m x := by
  have hm' := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  unfold eps
  positivity

theorem threshold_eps {m x : ℝ} (hm : 1 < m) (hx : 0 < x) :
    threshold (eps m x) x = m * eps m x := by
  have hm' := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  unfold eps threshold
  field_simp
  ring

theorem lower_lt {e : ℝ} (he : 0 < e) : lower e - 1 < e := by
  unfold lower
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]

theorem K_upper {e : ℝ} (he : 0 < e) : K e < e := by
  have hp := lower_pos e
  exact lt_of_le_of_lt (sub_le_self _ (show 0 ≤ (lower e - 1)^2 / lower e / e by positivity))
    ((Real.log_le_sub_one_of_pos hp).trans_lt (lower_lt he))

theorem K_nonneg {e : ℝ} (he : 0 < e) : 0 ≤ K e := by
  have h := inactive_bound he.le (le_refl (0:ℝ))
  have h' : 0 ≤ e*K e := by simpa using h
  exact nonneg_of_mul_nonneg_right h' he

theorem interior_eps {m x : ℝ} (hm : 1 < m) (hx : 0 < x)
    (hbig : m < (m-1)*x*x) : Interior (eps m x) x := by
  have he := eps_positive hm hx
  have ht := threshold_eps hm hx
  have h1 := lt_mul_of_one_lt_left he hm
  refine ⟨he,hx,ht.symm ▸ h1,ht.symm ▸ (lower_lt he).trans h1,?_,?_⟩
  · unfold excess
    rw [ht]
    have hm' := sub_pos.mpr hm
    have hm0 : 0 < m := by linarith
    unfold eps
    apply sub_pos.mpr
    field_simp
    nlinarith
  · rw [ht]
    nlinarith [mul_lt_mul_of_pos_right hbig he]

theorem gap_eq {m x : ℝ} (hm : 1 < m) (hx : 0 < x) :
    gap m x = active (eps m x) (m * eps m x) x - eps m x * K (eps m x) := by
  unfold gap balance active excess
  rw [threshold_eps hm hx]
  ring

theorem gap_start {m x : ℝ} (hm : 1 < m) (hx : 0 < x)
    (hbig : m = (m-1)*x*x) : gap m x < 0 := by
  let e := eps m x
  let t := m*e
  have he : 0 < e := eps_positive hm hx
  have hte : e < t := lt_mul_of_one_lt_left he hm
  have ht : 0 < t := he.trans hte
  have heq : t = threshold e x := (threshold_eps hm hx).symm
  have hh : t = (t-e)*x*x := by unfold t; linear_combination e * hbig
  have hx1 : 1 < x := by
    by_contra! h
    have hxx := mul_le_mul_of_nonneg_right h hx.le
    nlinarith [mul_le_mul_of_nonneg_left (show x*x ≤ 1 by linarith) (sub_pos.mpr hm).le]
  have htx : t < x := by
    have hi : 0 < excess e x := by
      unfold excess
      rw [← heq]
      unfold t e eps
      have hm' := sub_pos.mpr hm
      have hm0 : 0 < m := by linarith
      apply sub_pos.mpr
      field_simp
      nlinarith
    exact (show t < x/(1+x) by rw [heq]; exact sub_pos.mp hi).trans (div_lt_self hx (by linarith))
  obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope (active e t) (fun y => (threshold e y - t)/y) htx
      (fun u hu => (active_deriv ht (ht.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => active_deriv ht (ht.trans hu.1))
  have hp := ht.trans hu.1
  have hi : (threshold e u - t)/u = (x-u)*((t-e)*x*u-t)/(x*u*(1+u)^2) := by
    rw [heq]
    unfold threshold
    field_simp
    ring
  have hn : (threshold e u - t)/u < 0 := by
    rw [hi]
    have h1 : (t-e)*x*u < t := (mul_lt_mul_of_pos_left hu.2
      (mul_pos (sub_pos.mpr hte) hx)).trans_eq hh.symm
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hu.2)
      (sub_neg.mpr h1)) (by positivity)
  rw [hd] at hn
  have hb : active e t t ≤ e*K e := by
    simpa [active, div_self ht.ne'] using inactive_bound he.le ht.le
  rw [gap_eq hm hx]
  exact sub_neg.mpr ((sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr htx)).mp hn)).trans_le hb)

theorem active_large {x e t : ℝ} (h : Interior e x) (heq : t = threshold e x)
    (hs : t ≤ 1/16) : e * K e < active e t x := by
  have he := h.epsilon
  have ht : e < t := by rw [heq]; exact h.larger
  have hp := he.trans ht
  have hb : active e t t ≤ e*K e := by
    simpa [active, div_self hp.ne'] using inactive_bound he.le hp.le
  have ha := active_move (e := e) hp (by norm_num : (0:ℝ) < 1/4) (by norm_num : (0:ℝ) < 1)
  have hc : e * K e < e * Real.log (1+1) + (1/(1+1)-1/4) - t * Real.log (1/(1/4)) := by
    have h1 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 1+1)
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/(1/4))
    norm_num at h1 h2 ⊢
    nlinarith [mul_nonneg he.le h1, mul_le_mul_of_nonneg_left h2 hp.le,
      mul_lt_mul_of_pos_left (K_upper he) he, mul_lt_mul_of_pos_left (ht.trans_le hs) he]
  have hd := active_max h.upper hp ht heq (by rw [heq]; exact h.right)
    (show t ≤ 1 by linarith)
  exact (lt_max_iff.mp ((hc.trans_le ha).trans_le hd)).resolve_left (not_lt.mpr hb)

theorem threshold_low {e x : ℝ} (h : Interior e x) (hz : balance e x = 0) :
    1/16 < threshold e x := by
  by_contra! hh
  have hc := active_large h rfl hh
  unfold active at hc
  unfold balance excess at hz
  linarith

def cut (m : ℝ) := Real.sqrt (m/(m-1))

theorem cut_pos {m : ℝ} (hm : 1 < m) : 0 < cut m := by
  have hm' := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  unfold cut
  positivity

theorem cut_eq {m : ℝ} (hm : 1 < m) : m = (m-1)*cut m*cut m := by
  have hm' := sub_pos.mpr hm
  have hm0 : 0 < m := by linarith
  unfold cut
  rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  field_simp

theorem above_cut {m x : ℝ} (hm : 1 < m) (hx : cut m < x) : Interior (eps m x) x := by
  have hc := cut_pos hm
  apply interior_eps hm (hc.trans hx)
  rw [mul_assoc, ← sq]
  have h := cut_eq hm
  rw [mul_assoc, ← sq] at h
  exact h.trans_lt (mul_lt_mul_of_pos_left (by nlinarith) (sub_pos.mpr hm))

theorem gap_positive {m x : ℝ} (hm : 1 < m) (hx : cut m < x)
    (hu : 16*m/(m-1) ≤ x) : 0 < gap m x := by
  have h := above_cut hm hx
  have hp := h.upper
  have h₁ : 0 < m := by linarith
  have h₂ := sub_pos.mpr hm
  have ht : m*eps m x ≤ 1/16 := by
    have h3 := (div_le_iff₀ h₂).mp hu
    unfold eps
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h3 hp.le]
  rw [gap_eq hm hp]
  exact sub_pos.mpr (active_large h (threshold_eps hm hp).symm ht)

theorem eps_analytic {m x : ℝ} (hm : 1 < m) (hx : 0 < x) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => eps p.1 p.2) (m,x) := by
  have h1 : 0 < m := by linarith
  have h2 := sub_pos.mpr hm
  have hf : AnalyticAt ℝ (fun p : ℝ × ℝ => p.1) (m,x) := analyticAt_fst
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (m,x) := analyticAt_snd
  exact hs.div ((analyticAt_const.add hs).mul
    (hf.add ((hf.sub analyticAt_const).mul hs)))
    (show (1+x) * (m+(m-1)*x) ≠ 0 by positivity)

theorem gap_analytic {m x : ℝ} (hm : 1 < m) (hx : 0 < x) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => gap p.1 p.2) (m,x) := by
  have h1 : 0 < m := by linarith
  have he := eps_analytic hm hx
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => p.2) (m,x) := analyticAt_snd
  have h := (analyticAt_const (v := (1:ℝ))).add hs
  have ha : 1+x ≠ 0 := by positivity
  have ht : AnalyticAt ℝ (fun p : ℝ × ℝ => threshold (eps p.1 p.2) p.2) (m,x) :=
    (hs.div (h.pow 2) (pow_ne_zero 2 ha)).add ((he.mul hs).div h ha)
  have hk := (K_analytic (eps m x)).comp_of_eq he rfl
  have hp : 0 < threshold (eps m x) x := by
    rw [threshold_eps hm hx]
    exact mul_pos h1 (eps_positive hm hx)
  exact (he.mul (((analyticAt_log (show 0 < 1+x by positivity)).comp_of_eq h rfl).sub hk)).add
    ((hs.div h ha).sub ht) |>.sub
      (ht.mul ((analyticAt_log (div_pos hx hp)).comp_of_eq (hs.div ht hp.ne') rfl))

theorem exists_contact {m : ℝ} (hm : 1 < m) :
    ∃ x, cut m < x ∧ gap m x = 0 := by
  let u := max (cut m+1) (16*m/(m-1))
  have hc := cut_pos hm
  have hu : cut m < u := lt_of_lt_of_le (by linarith : cut m < cut m + 1) (le_max_left _ _)
  have ha : ContinuousOn (gap m) (Set.Icc (cut m) u) := by
    intro x hx
    exact ((gap_analytic hm (hc.trans_le hx.1)).continuousAt.comp_of_eq
      ((continuousAt_const (y := m)).prodMk continuousAt_id) rfl).continuousWithinAt
  have hl : gap m (cut m) < 0 := gap_start hm hc (cut_eq hm)
  have hh := gap_positive hm hu (le_max_right _ _)
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hu.le ha
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hl.le,hh.le⟩)
  exact ⟨x,hx.1.lt_of_ne (by rintro rfl; linarith),h⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Range -/

/-! ## Contact -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- Derivative of epsilon times the lower contact. The derivative of the
stationary location cancels without needing to evaluate it. -/
theorem low_deriv {e : ℝ} (he : 0 < e) :
    HasDerivAt (fun z => z * K z) (Real.log (lower e)) e := by
  have h := (lower_analytic e).differentiableAt.hasDerivAt
  have hl := lower_pos e
  have ht : (lower e - e)*lower e = 1 := by
    rw [show lower e - e = lower (-e) by unfold lower; rw [neg_sq]; ring, lower_mul]
  have hd := ((hasDerivAt_id' e).mul (h.log hl.ne')).sub
    (((h.sub_const 1).pow 2).div h hl.ne')
  refine HasDerivAt.congr_of_eventuallyEq (f :=
    fun z => z * Real.log (lower z) - (lower z - 1)^2 / lower z) ?_ ?_
  · convert hd using 1
    norm_num [Pi.pow_apply]
    field_simp
    linear_combination (deriv lower e) * ht
  · filter_upwards [lt_mem_nhds he] with z hz
    unfold K
    field_simp

theorem eps_deriv {m x : ℝ} (hm : 1 < m) (hx : 0 < x) :
    HasDerivAt (eps m) ((m - (m-1)*x*x)/((1+x)*(m+(m-1)*x))^2) x := by
  have h1 : 0 < m := by linarith
  have h2 := sub_pos.mpr hm
  have hd := hasDerivAt_id' x
  have hh := hd.div ((hd.const_add 1).mul ((hd.const_mul (m-1)).const_add m))
    (show (1+x)*(m+(m-1)*x) ≠ 0 by positivity)
  convert hh using 1
  · rfl
  simp only [Pi.mul_apply]
  ring

theorem gap_deriv {m x : ℝ} (hm : 1 < m) (hx : cut m < x)
    (hz : gap m x = 0) :
    ∃ k : ℝ, 0 < k ∧ HasDerivAt (gap m) k x := by
  have h := above_cut hm hx
  have hp := h.upper
  have h0 : 0 < m := by linarith
  have hm1 := sub_pos.mpr hm
  let e := eps m x
  let t := m*e
  let q := (m - (m-1)*x*x)/((1+x)*(m+(m-1)*x))^2
  have he : 0 < e := h.epsilon
  have ht : 0 < t := mul_pos h0 he
  have hte : t = threshold e x := (threshold_eps hm hp).symm
  have hq : q < 0 := by
    have hh := cut_eq hm
    have hbig : m < (m-1)*x*x := by
      have hc := cut_pos hm
      nlinarith [mul_lt_mul_of_pos_left (show cut m * cut m < x*x by nlinarith) hm1]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hbig) (by positivity)
  let B := Real.log (1+x) - m * Real.log (x/t) - Real.log (lower e)
  have hB : B < 0 := by
    have hz' : e * Real.log (1+x) + (x/(1+x) - t) - t * Real.log (x/t)
        - e * K e = 0 := (gap_eq hm hp).symm.trans hz
    have hu : e * K e = e * Real.log (lower e) - cost e := by
      unfold K cost
      field_simp
    have hh : 0 < x/(1+x) - t := by rw [hte]; exact h.mass
    have hc := cost_pos he
    have hb : e*B < 0 := by
      unfold B
      unfold t at *
      linarith
    exact neg_of_mul_neg_right hb he.le
  refine ⟨q*B, mul_pos_of_neg_of_neg hq hB, ?_⟩
  have hd := hasDerivAt_id' x
  have hden : 1+x ≠ 0 := by positivity
  have de : HasDerivAt (eps m) q x := eps_deriv hm hp
  have dt := de.const_mul m
  have hc := (((de.mul ((hd.const_add 1).log hden)).add
    ((hd.div (hd.const_add 1) hden).sub dt)).sub
    (dt.mul ((hd.div dt ht.ne').log (div_pos hp ht).ne'))).sub
      ((low_deriv he).comp x de)
  have hu : (gap m) =ᶠ[𝓝 x] (fun y => active (eps m y) (m * eps m y) y - eps m y * K (eps m y)) := by
    filter_upwards [lt_mem_nhds hp] with y hy using gap_eq hm hy
  apply HasDerivAt.congr_of_eventuallyEq _ hu
  convert hc using 1
  · rfl
  unfold B
  have hs : e / (1+x) + 1/(1+x)^2 = t / x := by
    rw [hte]
    unfold threshold
    field_simp
    ring
  change q * (Real.log (1+x) - m * Real.log (x/t) - Real.log (lower e)) =
    q * Real.log (1+x) + e * (1 / (1+x)) +
    ((1*(1+x)-x*1)/(1+x)^2 - m*q) -
    (m*q * Real.log (x/t) + t * (((1*t-x*(m*q))/t^2)/(x/t))) -
    Real.log (lower e) * q
  have hcancel : t * (((1*t-x*(m*q))/t^2)/(x/t)) = t/x - m*q := by
    field_simp
  rw [hcancel, ← hs]
  ring

theorem K_strict {e f : ℝ} (he : 0 < e) (h : e < f) : K e < K f := by
  have hf := he.trans h
  have hl := lower_gt he
  have hp := lower_pos e
  have hi := inactive_bound hf.le (sub_nonneg.mpr hl.le)
  rw [show 1+(lower e-1) = lower e by ring] at hi
  have hh : (lower e-1)/lower e - (lower e-1) = -cost e := by
    unfold cost; field_simp; ring
  rw [hh] at hi
  have hc : K e = Real.log (lower e) - cost e / e := rfl
  have hh' := div_lt_div_of_pos_left (cost_pos he) he h
  rw [hc]
  apply lt_of_lt_of_le (show Real.log (lower e) - cost e/e < Real.log (lower e) - cost e/f by linarith)
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ hf
  rw [mul_sub, mul_div_cancel₀ _ hf.ne']
  linarith

theorem candidate_value {e x : ℝ} (h : Interior e x) (hz : balance e x = 0) :
    candidate e x = K e + (threshold e x / e - 1) * rate e x := by
  have hs := shifted_eq h.epsilon.ne' hz (add_pos (cost_pos h.epsilon) h.mass).ne'
  have he := h.epsilon
  unfold shifted at hs
  rw [rate_eq] at hs ⊢
  field_simp
  linarith

theorem K_dominates {m x y : ℝ} (hm : 1 < m) (hx : cut m < x)
    (hy : cut m < y) (hx0 : gap m x = 0) (hy0 : gap m y = 0) :
    K (eps m y) ≤ K (eps m x) := by
  have h := above_cut hm hx
  have g := above_cut hm hy
  have hs := support h.epsilon.le h.upper (h.epsilon.trans h.larger) h.larger rfl
    h.right hx0 (candidate_mem g)
  rw [candidate_value g hy0, threshold_eps hm g.upper, threshold_eps hm h.upper,
    mul_div_cancel_right₀ _ g.epsilon.ne'] at hs
  apply le_of_mul_le_mul_left _ h.epsilon
  linarith

theorem contact_unique {m x y : ℝ} (hm : 1 < m) (hx : cut m < x)
    (hy : cut m < y) (hx0 : gap m x = 0) (hy0 : gap m y = 0) : x = y := by
  have h := above_cut hm hx
  have g := above_cut hm hy
  have he := le_antisymm (le_of_not_gt (fun h' =>
    (K_strict g.epsilon h').not_ge (K_dominates hm hy hx hy0 hx0)))
    (le_of_not_gt (fun h' => (K_strict h.epsilon h').not_ge (K_dominates hm hx hy hx0 hy0)))
  change eps m x = eps m y at he
  have h1 : 0 < m := by linarith
  have h2 := sub_pos.mpr hm
  have hp := h.upper
  have hq := g.upper
  have hc := cut_pos hm
  have hh : m < (m-1)*x*y := by
    have h' := mul_lt_mul_of_pos_left (mul_lt_mul hx hy.le hc hp.le) h2
    nlinarith [cut_eq hm]
  unfold eps at he
  field_simp at he
  have hz : (x-y) * ((m-1)*x*y - m) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hh).ne')

def high (m : ℝ) := if h : 1 < m then (exists_contact h).choose else 0

theorem high_spec {m : ℝ} (hm : 1 < m) : cut m < high m ∧ gap m (high m) = 0 := by
  simpa [high, hm] using (exists_contact hm).choose_spec

theorem high_analytic {m : ℝ} (hm : 1 < m) : AnalyticAt ℝ high m := by
  obtain ⟨hx,hz⟩ := high_spec hm
  obtain ⟨k,hk,hd⟩ := gap_deriv hm hx hz
  obtain ⟨f,hf,hf0,hzero,_⟩ := branch (H := gap) (gap_analytic hm ((cut_pos hm).trans hx))
    hz hd hk.ne'
  have hc : ContinuousAt cut m := by unfold cut; fun_prop (disch := linarith)
  apply hf.congr
  filter_upwards [lt_mem_nhds hm, hzero, hc.eventually_lt hf.continuousAt (by rwa [hf0])]
    with n hn he h
  exact contact_unique hn h (high_spec hn).1 he (high_spec hn).2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Range -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def parameter (m : ℝ) := eps m (high m)
def budget (m : ℝ) := rate (parameter m) (high m)

theorem parameter_analytic {m : ℝ} (hm : 1 < m) : AnalyticAt ℝ parameter m :=
  (eps_analytic hm ((cut_pos hm).trans (high_spec hm).1)).comp_of_eq
    (analyticAt_id.prod (high_analytic hm)) rfl

theorem admissible {m : ℝ} (hm : 1 < m) : Interior (parameter m) (high m) :=
  above_cut hm (high_spec hm).1

theorem budget_analytic {m : ℝ} (hm : 1 < m) : AnalyticAt ℝ budget m := by
  have hi := admissible hm
  have hp := hi.upper
  have hh := high_analytic hm
  have he := parameter_analytic hm
  have ht : AnalyticAt ℝ (fun z => threshold (parameter z) (high z)) m := by
    have h := (analyticAt_const (v := (1:ℝ))).add hh
    have h1 : 1+high m ≠ 0 := by positivity
    exact (hh.div (h.pow 2) (pow_ne_zero 2 h1)).add ((he.mul hh).div h h1)
  have hl := (lower_analytic (parameter m)).comp_of_eq he rfl
  have hc : AnalyticAt ℝ (fun z => cost (parameter z)) m :=
    ((hl.sub analyticAt_const).pow 2).div hl (lower_pos (parameter m)).ne'
  have hd := (add_pos (cost_pos hi.epsilon) hi.mass).ne'
  have hs := hi.epsilon.trans hi.larger
  exact (hc.div (hc.add ((hh.div (analyticAt_const.add hh)
    (show 1+high m ≠ 0 by positivity)).sub ht)) hd).mul
    ((analyticAt_log (div_pos hp hs)).comp_of_eq (hh.div ht hs.ne') rfl)

theorem Interior.lt_one {e x : ℝ} (h : Interior e x) : threshold e x < 1 := by
  have hx := h.upper
  exact (sub_pos.mp h.mass).trans ((div_lt_one (by positivity)).2 (by linarith))

theorem budget_at_least {m : ℝ} (hm : 1 < m) (hu : m ≤ 2) :
    Real.log (high m) ≤ 8192 * budget m := by
  let e := parameter m
  let x := high m
  let t := threshold e x
  have hi := admissible hm
  have he : 0 < e := hi.epsilon
  have hx : 0 < x := hi.upper
  have ht : 0 < t := he.trans hi.larger
  have ht1 : t < 1 := hi.lt_one
  have hte : t = m*e := threshold_eps hm hx
  have ht0 : 1/16 < t := threshold_low hi (high_spec hm).2
  have he1 : 1/32 < e := by nlinarith
  have he2 : e < 1 := hi.larger.trans ht1
  have hc : 1/5120 < cost e := by
    rw [cost_eq]
    have h1 : Real.sqrt (4+e^2) < 3 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hh : excess e x < 1 := by
    have ha : x/(1+x) < 1 := (div_lt_one (by positivity)).2 (by linarith)
    exact (sub_lt_self _ ht).trans ha
  have hw : 1 ≤ 8192 * (cost e / (cost e + excess e x)) := by
    rw [← mul_div_assoc, le_div_iff₀ (add_pos (cost_pos he) hi.mass)]
    linarith
  have htx : t < x := (sub_pos.mp hi.mass).trans (div_lt_self hx (by linarith))
  have hp := Real.log_pos ((one_lt_div ht).2 htx)
  have hl := Real.log_le_log hx (show x ≤ x/t by rw [le_div_iff₀ ht]; nlinarith)
  change Real.log x ≤ 8192 * (cost e / (cost e + excess e x) * Real.log (x/t))
  rw [← mul_assoc]
  exact hl.trans (le_mul_of_one_le_left hp.le hw)

theorem budget_small {m : ℝ} (hm : 2 < m) : (m-2) * budget m ≤ 1 := by
  have h := admissible (by norm_num : (1:ℝ) < 2)
  have hm1 : 1 < m := by linarith
  have g := admissible hm1
  have hs := support h.epsilon.le h.upper (h.epsilon.trans h.larger) h.larger rfl
    h.right (high_spec (by norm_num : (1:ℝ) < 2)).2 (candidate_mem g)
  have ht : threshold (parameter m) (high m) = m * parameter m := threshold_eps hm1 g.upper
  have ht2 : threshold (parameter 2) (high 2) = 2 * parameter 2 :=
    threshold_eps (by norm_num) h.upper
  rw [candidate_value g (high_spec hm1).2, ht, ht2, mul_div_cancel_right₀ _ g.epsilon.ne'] at hs
  have hb := (K_upper h.epsilon).trans (h.larger.trans h.lt_one)
  unfold budget
  apply le_of_mul_le_mul_left _ h.epsilon
  linarith [mul_nonneg h.epsilon.le (K_nonneg g.epsilon), mul_lt_mul_of_pos_left hb h.epsilon]

theorem budget_surj {L : ℝ} (hL : 0 < L) : ∃ m : ℝ, 1 < m ∧ budget m = L := by
  let B := Real.exp (8192*L)
  let a := 1 + 1/B^2
  let b := 2 + 1/L
  have hB : 1 < B := Real.one_lt_exp_iff.mpr (by positivity)
  have hp : 0 < B := by linarith
  have ha : 1 < a := by unfold a; exact lt_add_of_pos_right _ (by positivity)
  have ha2 : a ≤ 2 := by
    have ht := one_div_le_one_div_of_le zero_lt_one (show 1 ≤ B^2 by nlinarith)
    unfold a
    linarith
  have hb : 2 < b := by unfold b; exact lt_add_of_pos_right _ (by positivity)
  have h1 : L ≤ budget a := by
    have hcut : B ≤ cut a := by
      have hc := cut_pos ha
      have hh := cut_eq ha
      have hq : (a-1)*B*B = 1 := by unfold a; field_simp; ring
      by_contra! hs
      nlinarith [mul_lt_mul_of_pos_left (show cut a * cut a < B*B by nlinarith) (sub_pos.mpr ha)]
    have hlog := Real.log_le_log hp (hcut.trans (high_spec ha).1.le)
    unfold B at hlog
    rw [Real.log_exp] at hlog
    linarith [budget_at_least ha ha2]
  have h2 : budget b ≤ L := by
    have hh := budget_small hb
    rw [show b-2 = 1/L by unfold b; ring, one_div, ← div_eq_inv_mul] at hh
    exact (div_le_one hL).mp hh
  have hc : ContinuousOn budget (Set.Icc a b) :=
    fun _ h => (budget_analytic (ha.trans_le h.1)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,he⟩ := intermediate_value_Icc' (ha2.trans hb.le) hc
    (show L ∈ Set.Icc _ _ from ⟨h2,h1⟩)
  exact ⟨m,ha.trans_le hm.1,he⟩

theorem all_rates {L : ℝ} (hL : 0 < L) :
    ∃ e x : ℝ, Interior e x ∧ balance e x = 0 ∧ rate e x = L ∧
      IsGreatest (values L) (candidate e x) := by
  obtain ⟨m,hm,he⟩ := budget_surj hL
  have h := admissible hm
  have hz := (high_spec hm).2
  exact ⟨parameter m,high m,h,hz,he,he ▸ candidate_max h hz⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization
