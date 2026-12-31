module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Optimum
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.LHopital

@[expose] public section
noncomputable section

/-! ## Endpoint -/

/-! ## Endpoint -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

def E (L : ℝ) := parameter (mu L)
def Z (L : ℝ) := 1/(1+high (mu L))

def H (e : ℝ) := (cost e+1-e)/cost e
def J (e : ℝ) := K e - (Real.log e + 1/e-1)
def Ht (e z : ℝ) := H e+z*((e+z-2)/cost e)
def A (e z : ℝ) := 1/e-1-z/e
def N (m : ℝ) := Real.log m+1-m
def B (e z m : ℝ) := -dslope Real.log 1 (1-z) * (-1) - 1/e + A e z*dslope N 1 m

variable {L e : ℝ}

theorem identities (hl : 0 < L) :
    let e := E L
    let z := Z L
    let m := mu L
    0 < e ∧ 0 < z ∧ z < 1 ∧ 1 < m ∧
    m-1 = z*A e z ∧
    Real.log (high m/level m) = L*Ht e z ∧
    z = Real.exp (-L*Ht e z)/(e+z) ∧
    J e = z*(B e z m - A e z*L*Ht e z) ∧
    optimum L = K e + z*A e z*L := by
  let m := mu L
  let e := E L
  let z := Z L
  have hm : 1 < m := (mu_spec hl).1
  have hp : 0 < m := by linarith
  have hv := admissible hm
  have hx := hv.upper
  have he : 0 < e := hv.epsilon
  have hc := cost_pos he
  have ht : 0 < level m := level_pos hm
  have hz : 0 < z := by unfold z Z; change 0 < 1/(1+high m); positivity
  have hu : z < 1 := by
    change 1/(1+high m) < 1
    rw [div_lt_one (by positivity)]; linarith
  have h1 : high m/(1+high m) = 1-z := by
    change _ = 1-1/(1+high m)
    field_simp
    ring
  have h2 : level m = (1-z)*(e+z) := by
    rw [level_eq hm,threshold]
    change _ + e*high m/(1+high m) = (1-1/(1+high m))*(e+1/(1+high m))
    field_simp
    ring
  have h3 : m*e = (1-z)*(e+z) := h2
  have h4 : m-1 = z*A e z := by
    unfold A; field_simp; linarith
  have ht' : Ht e z = (cost e+excess e (high m))/cost e := by
    unfold Ht H excess
    rw [h1,show threshold e (high m) = (1-z)*(e+z) from (level_eq hm).symm.trans h2]
    field_simp
    ring
  have hr : Real.log (high m/level m) = L*Ht e z := by
    have hb : cost e/(cost e+excess e (high m))*Real.log (high m/level m) = L := by
      rw [level_eq hm]; exact (mu_spec hl).2
    rw [ht',← hb]
    have hh : 0 < cost e+excess e (high m) := add_pos hc hv.mass
    field_simp
  have heq : z = Real.exp (-L*Ht e z)/(e+z) := by
    rw [neg_mul,← hr,Real.exp_neg,Real.exp_log (by positivity),h2]
    have hx' : z*high m = 1-z := by rw [← h1]; change 1/(1+high m)*_ = _; ring
    field_simp
    nlinarith
  refine ⟨he,hz,hu,hm,h4,hr,heq,?_,?_⟩
  · have hbal : e*(Real.log (1+high m)-K e)+(high m/(1+high m)-level m)-
        level m*Real.log (high m/level m) = 0 := by
      rw [level_eq hm]; exact (high_spec hm).2
    have hlog : Real.log (1+high m) =
        Real.log (high m/level m) + Real.log m + Real.log e - Real.log (1-z) := by
      rw [← h1,Real.log_div hx.ne' ht.ne',Real.log_div hx.ne' (by positivity),
        show level m = m*e from rfl,Real.log_mul hp.ne' he.ne']
      ring
    rw [hlog,h1,hr,show level m = m*e from rfl] at hbal
    have hN : (m-1)*dslope N 1 m = N m := by
      simpa [N] using (sub_smul_dslope_of_zero (f:=N) (a:=1) (by simp [N]) m)
    have hlog' : -z * dslope Real.log 1 (1-z) = Real.log (1-z) := by
      simpa using (sub_smul_dslope_of_zero (f:=Real.log) Real.log_one (1-z))
    rw [h4] at hN
    rw [N] at hN
    change J e = z*(B e z m-A e z*L*Ht e z)
    unfold J B
    apply mul_left_cancel₀ he.ne'
    field_simp
    linear_combination -hbal - e*hN + e*hlog' - e*L*Ht e z*h4
  · rw [optimum_eq hl]
    change K e+(m-1)*L = K e+z*A e z*L
    rw [h4]

theorem optimum_limit (h : Endpoint e) : Tendsto optimum atTop (𝓝 (K e)) := by
  have ht : Tendsto (fun L : ℝ => L/scale) atTop atTop :=
    tendsto_id.atTop_div_const scale_pos
  have hh := ((price_cap h).2.comp ht).mul_const scale
  simpa only [Function.comp_def,price,mul_div_cancel₀ _ scale_pos.ne',
    div_mul_cancel₀ _ scale_pos.ne'] using hh

theorem E_limit (h : Endpoint e) : Tendsto E atTop (𝓝 e) := by
  have ht := optimum_limit h
  have hh := (ht.comp (show Tendsto (fun L : ℝ => L/2) atTop atTop from
    tendsto_id.atTop_div_const (by norm_num))).const_mul 2
  have hk : Tendsto (fun L => 2*optimum (L/2)-optimum L) atTop (𝓝 (K e)) := by
    simpa [Function.comp_def,show 2*K e-K e = K e by ring] using hh.sub ht
  apply tendsto_order.mpr
  constructor
  · intro b hb
    rcases le_or_gt b 0 with h0|h0
    · filter_upwards [eventually_gt_atTop 0] with L hl
      exact h0.trans_lt (identities hl).1
    filter_upwards [eventually_gt_atTop 0,hk.eventually (lt_mem_nhds (K_strict h0 hb))] with L hl hv
    obtain ⟨_,_,_,_,_,hm⟩ := all_rates (by positivity : 0 < L/2)
    have hs := hm.1
    rw [← show optimum _ = _ from hm.csSup_eq] at hs
    have hu := dual_majorant (mu_spec hl).1 hs
    rw [optimum_eq hl] at hv
    by_contra! hn
    rcases hn.eq_or_lt with he|he
    · have hh : dual (mu L) = K b := congrArg K he
      linarith
    · have hh : dual (mu L) < K b := K_strict (identities hl).1 he
      linarith
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with L hl
    have hm := (mu_spec hl).1
    have hh := cap h hl
    rw [optimum_eq hl] at hh
    by_contra! hn
    have hu : K e < dual (mu L) := K_strict h.pos (hb.trans_le hn)
    nlinarith

theorem Z_decay (h : Endpoint e) (k : ℕ) :
    Tendsto (fun L => L^k*Z L) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).div_const (e/2)
  rw [zero_div] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop 0] with L hl
    exact mul_nonneg (pow_nonneg hl.le _) (identities hl).2.1.le
  filter_upwards [eventually_gt_atTop 0,(E_limit h).eventually
    (lt_mem_nhds (by linarith [h.pos] : e/2 < e))] with L hl he
  obtain ⟨hp,hz,hu,hm,_,_,heq,_⟩ := identities hl
  have hv := admissible hm
  have hc := cost_pos hp
  have hj : 1 ≤ Ht (E L) (Z L) := by
    have hr := (identities hl).2.2.2.2.2.1
    have hb : cost (E L)/(cost (E L)+excess (E L) (high (mu L)))*
        Real.log (high (mu L)/level (mu L)) = L := by
      rw [level_eq hm]; exact (mu_spec hl).2
    have hh : 0 < cost (E L)+excess (E L) (high (mu L)) := add_pos hc hv.mass
    rw [hr,div_mul_eq_mul_div,div_eq_iff hh.ne'] at hb
    apply le_of_mul_le_mul_left _ (mul_pos hc hl)
    have hv' : 0 < excess (E L) (high (mu L)) := hv.mass
    nlinarith
  rw [heq,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hl.le _)
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith))
    (by linarith [h.pos]) (by linarith)

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

/-! ## Speed -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

def Fast (f : ℝ → ℝ) (a : ℝ) := ∃ b : ℝ, Tendsto (fun L => L*(f L-a)) atTop (𝓝 b)
variable {a b : ℝ} {f g : ℝ → ℝ}

theorem Fast.tendsto (hf : Fast f a) : Tendsto f atTop (𝓝 a) := by
  obtain ⟨x,hx⟩ := hf
  have h := (tendsto_inv_atTop_zero.mul hx).add_const a
  rw [zero_mul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hl
  field_simp
  ring

theorem Fast.congr (hf : Fast f a) (h : f =ᶠ[atTop] g) : Fast g a := by
  obtain ⟨x,hx⟩ := hf
  exact ⟨x,hx.congr' (by filter_upwards [h] with L hl; rw [hl])⟩

theorem Fast.const (a : ℝ) : Fast (fun _ => a) a :=
  ⟨0,by simp⟩

theorem Fast.recip : Fast (fun L => 1/L) 0 := by
  refine ⟨1,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with L hl
  simp [hl.ne']

theorem Fast.add (hf : Fast f a) (hg : Fast g b) : Fast (fun L => f L + g L) (a+b) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x+y,(hx.add hy).congr (by intro; dsimp; ring)⟩

theorem Fast.sub (hf : Fast f a) (hg : Fast g b) : Fast (fun L => f L - g L) (a-b) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨x-y,(hx.sub hy).congr (by intro; dsimp; ring)⟩

theorem Fast.mul (hf : Fast f a) (hg : Fast g b) : Fast (fun L => f L * g L) (a*b) := by
  have hu := hf.tendsto
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  exact ⟨a*y+x*b,((hu.mul hy).add (hx.mul_const b)).congr (by intro; dsimp; ring)⟩

theorem Fast.comp (hf : Fast f a) (hg : AnalyticAt ℝ g a) :
    Fast (fun L => g (f L)) (g a) := by
  have hu := (hg.dslope a).continuousAt.tendsto.comp hf.tendsto
  obtain ⟨x,hx⟩ := hf
  refine ⟨_,(hx.mul hu).congr ?_⟩
  intro L
  dsimp
  rw [mul_assoc,← smul_eq_mul (f L-a),sub_smul_dslope]

theorem Fast.div (hf : Fast f a) (hg : Fast g b) (hb : b ≠ 0) :
    Fast (fun L => f L / g L) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact hf.mul (hg.comp (show AnalyticAt ℝ (fun z : ℝ => z⁻¹) b from analyticAt_id.inv hb))

theorem Fast.pow (hf : Fast f a) (k : ℕ) : Fast (fun L => f L ^ k) (a^k) :=
  hf.comp (g := fun z => z^k) (analyticAt_id.pow _)

theorem Z_fast (h : Endpoint a) (k : ℕ) : Fast (fun L => L^k * Z L) 0 := by
  refine ⟨0,(Z_decay h (k+1)).congr ?_⟩
  intro L
  simp [pow_succ',mul_assoc]

theorem cost_an (x : ℝ) : AnalyticAt ℝ cost x :=
  ((lower_analytic x |>.sub analyticAt_const).pow 2).div (lower_analytic x) (lower_pos x).ne'

theorem H_an (ha : 0 < a) : AnalyticAt ℝ H a :=
  (((cost_an a).add analyticAt_const).sub analyticAt_id).div (cost_an a) (cost_pos ha).ne'

theorem J_an (ha : 0 < a) : AnalyticAt ℝ J a :=
  (K_analytic a).sub (((analyticAt_id.log ha).add
    (analyticAt_const.div analyticAt_id ha.ne')).sub analyticAt_const)

theorem N_an : AnalyticAt ℝ N 1 :=
  ((analyticAt_id.log (by norm_num : (0:ℝ) < 1)).add analyticAt_const).sub analyticAt_id

theorem N_prime : deriv N 1 = 0 := by
  have hh := ((((hasDerivAt_id' (1:ℝ)).log one_ne_zero).add_const 1).sub
    (hasDerivAt_id' (1:ℝ))).deriv
  change deriv N 1 = _ at hh
  exact hh.trans (by norm_num)

theorem H_pos (h : Endpoint a) : 0 < H a := by
  have hc := cost_pos h.pos
  exact div_pos (by linarith [h.small]) hc

theorem J_zero (h : Endpoint a) : J a = 0 := by
  have ha := h.pos
  unfold J
  field_simp
  linarith [h.matchInfinity]

theorem K_prime (ha : 0 < a) : HasDerivAt K (cost a/a^2) a := by
  have hd := (K_analytic a).differentiableAt.hasDerivAt
  have hu := ((hasDerivAt_id' a).mul hd).unique (low_deriv ha)
  convert hd using 1
  change 1*(Real.log (lower a)-cost a/a)+a*deriv K a = _ at hu
  field_simp at hu ⊢
  linarith

theorem J_prime (ha : 0 < a) : HasDerivAt J (H a*(cost a/a^2)) a := by
  have hc := cost_pos ha
  have hi := hasDerivAt_id' a
  convert (K_prime ha).sub (((hi.log ha.ne').add
    ((hasDerivAt_const a (1:ℝ)).div hi ha.ne')).sub_const 1) using 1 <;> try rfl
  unfold H
  field_simp
  ring

theorem H_prime (ha : 0 < a) :
    HasDerivAt H (-(cost a+(1-a)*a/Real.sqrt (4+a^2))/cost a^2) a := by
  have hc := cost_pos ha
  have hd := cost_prime a
  convert (((hd.add_const 1).sub (hasDerivAt_id' a)).div hd hc.ne') using 1 <;> try rfl
  simp only [Pi.sub_apply]
  ring

theorem dslope_second (h : AnalyticAt ℝ f a) :
    deriv (deriv f) a = 2 * dslope (dslope f a) a a := by
  have hu : f = fun z => f a+(z-a)*dslope f a z := by
    ext z
    rw [← smul_eq_mul,sub_smul_dslope]; ring
  have hg := h.dslope a
  have hh : deriv f =ᶠ[𝓝 a] fun z => dslope f a z+(z-a)*deriv (dslope f a) z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    conv => lhs; rw [hu]
    simpa using (((hasDerivAt_id' z).sub_const a).mul
      hz.differentiableAt.hasDerivAt |>.const_add (f a)).deriv
  rw [hh.deriv_eq,dslope_same]
  simpa [two_mul] using! (hg.differentiableAt.hasDerivAt.add
    (((hasDerivAt_id' a).sub_const a).mul hg.deriv.differentiableAt.hasDerivAt)).deriv

def F (a e : ℝ) := K e - J e / H a
def R (a : ℝ) := dslope (dslope (F a) a) a

theorem F_an (h : Endpoint a) : AnalyticAt ℝ (F a) a :=
  (K_analytic a).sub ((J_an h.pos).div analyticAt_const (H_pos h).ne')

theorem F_prime (_h : Endpoint a) (hb : 0 < b) :
    deriv (F a) b = (1-H b/H a)*(cost b/b^2) := by
  exact (((K_prime hb).sub ((J_prime hb).div_const (H a))).deriv).trans (by ring)

theorem R_id (h : Endpoint a) (b : ℝ) :
    K b = K a + J b / H a + (b-a)^2 * R a b := by
  have hu := sub_smul_dslope (F a) a b
  have hv := sub_smul_dslope (dslope (F a) a) a b
  rw [smul_eq_mul,dslope_same,F_prime h h.pos,div_self (H_pos h).ne'] at hv
  rw [smul_eq_mul] at hu
  rw [F,F] at hu
  rw [J_zero h,zero_div] at hu
  unfold R
  linear_combination -hu - (b-a)*hv

theorem R_value (h : Endpoint a) : R a a = -deriv H a * (cost a/a^2) / (2*H a) := by
  have hh : deriv (F a) =ᶠ[𝓝 a] fun b => (1-H b/H a)*(cost b/b^2) := by
    filter_upwards [lt_mem_nhds h.pos] with b hb using F_prime h hb
  have hu := dslope_second (F_an h)
  have ha := h.pos
  have hv : AnalyticAt ℝ (fun b => cost b / b^2) a :=
    (cost_an a).div (analyticAt_id.pow 2) (by positivity)
  have hh' := (((H_an ha).differentiableAt.hasDerivAt.div_const
    (H a)).const_sub 1 |>.mul hv.differentiableAt.hasDerivAt).deriv
  change deriv (fun b => (1-H b/H a)*(cost b/b^2)) a = _ at hh'
  rw [hh.deriv_eq,hh',div_self (H_pos h).ne'] at hu
  unfold R
  linear_combination -hu/2

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

/-! ## TailLimit -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

variable {a L : ℝ}
def S (a L : ℝ) := (1/L * B (E L) (Z L) (mu L)-A (E L) (Z L)*Ht (E L) (Z L)) /
    dslope J a (E L)
def T (a L : ℝ) := S a L * dslope H a (E L)+1/L*((E L+Z L-2)/cost (E L))
def W (a L : ℝ) := Real.exp (-(L^2*Z L)*T a L)/(E L+Z L)
def C (a L : ℝ) := -dslope Real.exp 0 (-(L^2*Z L)*T a L) * T a L/(E L+Z L) -
    1/L*(S a L+1/L)/(a*(E L+Z L))
def B₁ (a L : ℝ) := -(1/L)*dslope (dslope Real.log 1) 1 (1-Z L) + S a L/(E L*a)
    + 1/L*(A (E L) (Z L))^2*dslope (dslope N 1) 1 (mu L)
def Q (a L : ℝ) := Real.exp (-L*H a)
def s₀ (a : ℝ) := -(A a 0 * H a) / deriv J a

theorem exp_an (x : ℝ) : AnalyticAt ℝ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.exp_analytic x

theorem log_an : AnalyticAt ℝ Real.log 1 := analyticAt_id.log (by norm_num)

theorem J_pos (h : Endpoint a) : 0 < deriv J a := by
  rw [(J_prime h.pos).deriv]
  exact mul_pos (H_pos h) (div_pos (cost_pos h.pos) (by have := h.pos; positivity))

theorem S_id (h : Endpoint a) :
    ∀ᶠ L in atTop, E L-a = L*Z L*S a L := by
  have hd := ((J_an h.pos).dslope a).continuousAt.tendsto.comp (E_limit h)
  rw [dslope_same] at hd
  filter_upwards [eventually_gt_atTop 0,hd.eventually (lt_mem_nhds (J_pos h))] with L hl hu
  change 0 < dslope J a (E L) at hu
  obtain ⟨_,_,_,_,_,_,_,hj,_⟩ := identities hl
  rw [S,← mul_div_assoc,eq_div_iff hu.ne',← smul_eq_mul,sub_smul_dslope,J_zero h,sub_zero,hj]
  field_simp

theorem E_fast (h : Endpoint a) : Fast E a := by
  have he := E_limit h
  have hz : Tendsto Z atTop (𝓝 0) := by simpa using Z_decay h 0
  have hu : Tendsto (fun L => A (E L) (Z L)) atTop (𝓝 (A a 0)) :=
    (((tendsto_const_nhds.div he h.pos.ne').sub_const 1).sub (hz.div he h.pos.ne'))
  have hm : Tendsto mu atTop (𝓝 1) := by
    have hv := (hz.mul hu).add_const 1
    rw [zero_mul,zero_add] at hv
    refine hv.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hl
    exact (eq_sub_iff_add_eq.mp (identities hl).2.2.2.2.1.symm)
  have hd := hz.const_sub 1
  rw [sub_zero] at hd
  have hb : Tendsto (fun L => B (E L) (Z L) (mu L)) atTop (𝓝 (B a 0 1)) := by
    simp only [B,sub_zero,neg_mul_neg,mul_one]
    exact (((log_an.dslope 1).continuousAt.tendsto.comp hd).sub
      (tendsto_const_nhds.div he h.pos.ne')).add
        (hu.mul ((N_an.dslope 1).continuousAt.tendsto.comp hm))
  have ht : Tendsto (fun L => Ht (E L) (Z L)) atTop (𝓝 (Ht a 0)) :=
    ((H_an h.pos).continuousAt.tendsto.comp he).add
      (hz.mul (((he.add hz).sub_const 2).div ((cost_an a).continuousAt.tendsto.comp he)
        (cost_pos h.pos).ne'))
  have hs : Tendsto (S a) atTop (𝓝 ((0 * B a 0 1-A a 0*Ht a 0)/dslope J a a)) :=
    (((Fast.recip.tendsto.mul hb).sub (hu.mul ht)).div
      (((J_an h.pos).dslope a).continuousAt.tendsto.comp he) (by rw [dslope_same]; exact (J_pos h).ne'))
  have hv := (Z_decay h 2).mul hs
  refine ⟨_,hv.congr' ?_⟩
  filter_upwards [S_id h] with L hl
  rw [hl]; ring

theorem Z0 (h : Endpoint a) : Fast Z 0 := by simpa using Z_fast h 0

theorem A_fast (h : Endpoint a) :
    Fast (fun L => A (E L) (Z L)) (A a 0) :=
  (((Fast.const 1).div (E_fast h) h.pos.ne').sub (Fast.const 1)).sub
    ((Z0 h).div (E_fast h) h.pos.ne')

theorem m_fast (h : Endpoint a) : Fast mu 1 := by
  have hu := ((Z0 h).mul (A_fast h)).add (Fast.const 1)
  rw [zero_mul,zero_add] at hu
  apply hu.congr
  filter_upwards [eventually_gt_atTop 0] with L hl
  exact eq_sub_iff_add_eq.mp (identities hl).2.2.2.2.1.symm

theorem B_fast (h : Endpoint a) :
    Fast (fun L => B (E L) (Z L) (mu L)) (-A a 0) := by
  have hx := (Fast.const 1).sub (Z0 h)
  rw [sub_zero] at hx
  have hu := ((hx.comp (log_an.dslope 1)).sub
    ((Fast.const 1).div (E_fast h) h.pos.ne')).add
      ((A_fast h).mul ((m_fast h).comp (N_an.dslope 1)))
  rw [dslope_same,Real.deriv_log,dslope_same,N_prime] at hu
  simpa [B,A,sub_eq_add_neg,add_comm] using hu

theorem Ht_fast (h : Endpoint a) :
    Fast (fun L => Ht (E L) (Z L)) (H a) := by
  have hv := (((E_fast h).add (Z0 h)).sub (Fast.const 2)).div ((E_fast h).comp (cost_an a))
    (cost_pos h.pos).ne'
  simpa [Ht] using ((E_fast h).comp (H_an h.pos)).add ((Z0 h).mul hv)

theorem S_fast (h : Endpoint a) : Fast (S a) (s₀ a) := by
  have hd := (E_fast h).comp ((J_an h.pos).dslope a)
  rw [dslope_same] at hd
  unfold S
  simpa [s₀] using ((Fast.recip.mul (B_fast h)).sub
    ((A_fast h).mul (Ht_fast h))).div hd (J_pos h).ne'

theorem T_fast (h : Endpoint a) : Fast (T a) (s₀ a * deriv H a) := by
  have hv := (((E_fast h).add (Z0 h)).sub (Fast.const 2)).div ((E_fast h).comp (cost_an a))
    (cost_pos h.pos).ne'
  unfold T
  simpa [dslope_same] using ((S_fast h).mul ((E_fast h).comp
    ((H_an h.pos).dslope a))).add (Fast.recip.mul hv)

theorem arg_fast (h : Endpoint a) : Fast (fun L => -(L^2*Z L)*T a L) 0 := by
  simpa using (((Fast.const 0).sub (Z_fast h 2)).mul (T_fast h))

theorem W_fast (h : Endpoint a) : Fast (W a) (1/a) := by
  unfold W
  simpa using ((arg_fast h).comp (exp_an _)).div
    ((E_fast h).add (Z0 h)) (by simpa using h.pos.ne')

theorem C_fast (h : Endpoint a) : Fast (C a) (-(s₀ a * deriv H a)/a) := by
  have he := (E_fast h).add (Z0 h)
  have hp : a+0 ≠ 0 := by simpa using h.pos.ne'
  have hv := (Fast.recip.mul ((S_fast h).add Fast.recip)).div
    ((Fast.const a).mul he) (mul_ne_zero h.pos.ne' hp)
  have hu := (arg_fast h).comp ((exp_an _).dslope 0)
  unfold C
  simpa [dslope_same] using ((((Fast.const 0).sub hu).mul (T_fast h)).div he hp).sub hv

theorem B₁_fast (h : Endpoint a) : Fast (B₁ a) (s₀ a/(a*a)) := by
  have hx := (Fast.const 1).sub (Z0 h)
  rw [sub_zero] at hx
  have hu := ((Fast.const 0).sub Fast.recip).mul (hx.comp ((log_an.dslope 1).dslope 1))
  have hv := (S_fast h).div ((E_fast h).mul (Fast.const a)) (mul_ne_zero h.pos.ne' h.pos.ne')
  have hw := (Fast.recip.mul ((A_fast h).pow 2)).mul
    ((m_fast h).comp ((N_an.dslope 1).dslope 1))
  unfold B₁
  simpa using (hu.add hv).add hw

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

/-! ## TailExpansion -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

variable {a L : ℝ}

theorem T_id (h : Endpoint a) :
    ∀ᶠ L in atTop, Ht (E L) (Z L)-H a = L*Z L*T a L := by
  filter_upwards [S_id h,eventually_gt_atTop 0] with L he hl
  have hv := sub_smul_dslope H a (E L)
  rw [he,smul_eq_mul] at hv
  rw [Ht,T,add_sub_right_comm,← hv,mul_add (L*Z L),← mul_assoc (L*Z L) (1/L),
    show L*Z L*(1/L) = Z L by field_simp]
  ring

theorem W_id (h : Endpoint a) : ∀ᶠ L in atTop, Z L = Q a L * W a L := by
  filter_upwards [T_id h,eventually_gt_atTop 0] with L ht hl
  obtain ⟨_,_,_,_,_,_,hz,_⟩ := identities hl
  rw [Q,W,← mul_div_assoc,← Real.exp_add,show -L*H a + -(L^2*Z L)*T a L =
    -L*Ht (E L) (Z L) by linear_combination L*ht]
  exact hz

theorem C_id (h : Endpoint a) : ∀ᶠ L in atTop, W a L = 1/a+L^2*Z L*C a L := by
  filter_upwards [S_id h,eventually_gt_atTop 0] with L he hl
  obtain ⟨he',hz,_⟩ := identities hl
  have ha := h.pos
  have hu := sub_smul_dslope Real.exp 0 (-(L^2*Z L)*T a L)
  rw [sub_zero,smul_eq_mul,Real.exp_zero] at hu
  rw [W,C]
  linear_combination (norm := (field_simp; ring)) -hu/(E L+Z L) - he/(a*(E L+Z L))

theorem B₁_id (h : Endpoint a) :
    ∀ᶠ L in atTop, B (E L) (Z L) (mu L) = -A a 0+L*Z L*B₁ a L := by
  filter_upwards [S_id h,eventually_gt_atTop 0] with L he hl
  obtain ⟨he',_,_,_,hm,_⟩ := identities hl
  have ha := h.pos
  have h₁ := sub_smul_dslope (dslope Real.log 1) 1 (1-Z L)
  have h₂ := sub_smul_dslope (dslope N 1) 1 (mu L)
  rw [dslope_same,Real.deriv_log,inv_one,smul_eq_mul] at h₁
  rw [dslope_same,N_prime,hm,smul_eq_mul] at h₂
  rw [B,B₁,show A a 0 = 1/a - 1 by simp [A]]
  linear_combination (norm := (field_simp; ring)) -h₁ - A (E L) (Z L)*h₂ + he/(a*E L)

def correction (a L : ℝ) :=
   A a 0 * W a L * C a L / H a - 1/L * (W a L)^2 * B₁ a L / H a +
     (W a L)^2 * A (E L) (Z L) * T a L / H a - (W a L)^2 * (S a L)^2 * R a (E L)

theorem correction_fast (h : Endpoint a) :
    Fast (correction a) (-(s₀ a)^2*R a a/a^2) := by
  have hd := (H_pos h).ne'
  have hw := W_fast h
  have hq := hw.pow 2
  have hc := Fast.const (H a)
  have hu := (((Fast.const (A a 0)).mul hw).mul (C_fast h)).div hc hd
  have hv := ((Fast.recip.mul hq).mul (B₁_fast h)).div hc hd
  have ht := ((hq.mul (A_fast h)).mul (T_fast h)).div hc hd
  have hr := (E_fast h).comp (((F_an h).dslope a).dslope a)
  convert ((hu.sub hv).add ht).sub ((hq.mul ((S_fast h).pow 2)).mul hr) using 1 <;> try rfl
  unfold R
  ring

theorem correction_id (h : Endpoint a) :
    ∀ᶠ L in atTop, K a-optimum L =
      Q a L * (A a 0/(a*H a)) + L^2*(Q a L)^2*correction a L := by
  filter_upwards [S_id h,T_id h,W_id h,C_id h,B₁_id h,eventually_gt_atTop 0]
    with L hs ht hw hc hb hl
  obtain ⟨_,_,_,_,_,_,_,hj,ho⟩ := identities hl
  rw [ho,R_id h (E L),hj,hs,hb,sub_eq_iff_eq_add.mp ht]
  have hh := H_pos h
  have ha := h.pos
  have hu : Z L- Q a L/a = L^2*(Q a L)^2*W a L*C a L := by
    conv => lhs; rw [hw,hc]
    rw [hw]
    ring
  unfold correction
  rw [hw] at hu ⊢
  linear_combination (norm := (field_simp; ring)) A a 0 * hu / H a

theorem limit (h : Endpoint a) :
    ∃ b : ℝ, Tendsto (fun L =>
      (K a-optimum L - Q a L*(A a 0/(a*H a)) + L^2*Q a L^2*((s₀ a)^2*R a a/a^2)) /
      (L*Q a L^2)) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := correction_fast h
  refine ⟨b,hb.congr' ?_⟩
  filter_upwards [correction_id h,eventually_gt_atTop 0] with L hl hu
  rw [hl]
  have hp : 0 < Q a L := Real.exp_pos _
  field_simp
  ring

def beta (y : ℝ) := 2*(1-y)/y^2
def A₁ (y : ℝ) := (1+y)*(1-y-y^2)/(scale*(1-y)*(2+y)^2)
def A₂ (y : ℝ) := Real.log 2*(1+y)^2*(1-y-y^2)^2*(2+y-y^2)/
  ((1-y)*y^5*(2+y)^2*(y^2+2*y+2))

theorem coefficients {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) (hp : phi y = 0) :
    let a := y*(2+y)/(1+y)
    2*H a = beta y ∧ A a 0/(a*H a)/scale = A₁ y ∧
    (s₀ a)^2*R a a/a^2*scale = A₂ y := by
  let a := y*(2+y)/(1+y)
  obtain ⟨h,hl,_⟩ := endpoint_of_phi hy hp
  have ha : 0 < a := h.pos
  have h0 := hy.1
  have h1 := sub_pos.mpr hy.2
  have hc : cost a = y^2/(1+y) := by
    unfold cost
    rw [hl,add_sub_cancel_left]
  have hh : H a = (1-y)/y^2 := by
    rw [H,hc]; unfold a; field_simp; ring
  have hs : Real.sqrt (4+a^2) = (y^2+2*y+2)/(1+y) := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr
    unfold a; field_simp; ring
  change 2*H a = _ ∧ A a 0/(a*H a)/scale = _ ∧ (s₀ a)^2*R a a/a^2*scale = _
  refine ⟨by rw [hh,beta]; ring,?_,?_⟩
  · rw [hh,A,A₁]
    have := scale_pos
    unfold a; field_simp; ring
  · rw [s₀,R_value h,(J_prime ha).deriv,(H_prime ha).deriv,hh,hc,hs,A,A₂]
    unfold a scale
    field_simp
    ring

theorem expansion {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) (hp : phi y = 0) :
    ∃ b : ℝ, Tendsto (fun r : ℝ =>
      ((Real.log (1+y)-y/(2+y))/scale - price r - A₁ y*2^(-beta y*r) +
        A₂ y*r^2*2^(-2*beta y*r)) / (r*2^(-2*beta y*r))) atTop (𝓝 b) := by
  let a := y*(2+y)/(1+y)
  obtain ⟨h,_,hk⟩ := endpoint_of_phi hy hp
  obtain ⟨hb,h₁,h₂⟩ := coefficients hy hp
  obtain ⟨b,hb'⟩ := limit h
  refine ⟨b,(hb'.comp (show Tendsto (fun r : ℝ => scale*r) atTop atTop from
    tendsto_id.const_mul_atTop scale_pos)).congr ?_⟩
  intro r
  have hq : (2:ℝ)^(-beta y*r) = Q a (scale*r) := by
    rw [Real.rpow_def_of_pos (by norm_num),← hb,Q]
    unfold a scale; ring_nf
  have hq' : (2:ℝ)^(-2*beta y*r) = Q a (scale*r)^2 := by
    rw [← hq,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
    ring_nf
  rw [Function.comp_apply,hq,hq',← hk,← h₁,← h₂,price]
  have := scale_pos
  unfold a; field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Tail

/-! ## Origin -/

/-! ## Origin -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

def τ (z : ℝ) := z*(1-z)
def p (z : ℝ) := 1/z-1+2*Real.log z
def v (e z : ℝ) := τ z+e^2/4
def u (e z : ℝ) := e/(2*z)
def kg (e : ℝ) := (K e-e/4+e^3/192)/e^5
def lg (w : ℝ) := (Real.log (1-w^2)+w^2)/w^4
def dg (w : ℝ) := (Real.log (1+w)-Real.log (1-w)-2*w)/w^3
def A (z : ℝ) := 1/(96*z^3)-1/(32*z^2)+1/192
def W (e z : ℝ) := -1/(16*z^2)+v e z*lg (u e z)/(16*z^4)+dg (u e z)/(16*z^3)
    + 1/192 - e^2*kg e

variable {x z e : ℝ}

theorem right : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem kg_lim : Tendsto kg (𝓝[>] 0) (𝓝 (1/2560)) := by
  let t (e : ℝ) := 2+Real.sqrt (4+e^2)
  have ht : Tendsto t (𝓝[>] 0) (𝓝 4) := by
    have hc : ContinuousAt t 0 := by unfold t; fun_prop
    have hz : t 0 = 4 := by simp [t,show Real.sqrt (4:ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]; norm_num
    exact hz ▸ hc.continuousWithinAt.tendsto
  have hk : K 0 = 0 := by linarith [show K 0 = -K 0 by simpa using oddK 0]
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun e => 1/t e - 1/4 + e^2/64)
    (g' := fun e => 5*e^4)
  · filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    have hu := Tail.K_prime he
    rw [cost_eq,show e^2/(2+Real.sqrt (4+e^2))/e^2 = 1/t e by unfold t; field_simp] at hu
    convert (hu.sub ((hasDerivAt_id' e).div_const 4)).add
      (((hasDerivAt_id' e).pow 3).div_const 192) using 1
    ring
  · exact Eventually.of_forall fun e => by simpa using! (hasDerivAt_id' e).pow 5
  · filter_upwards [self_mem_nhdsWithin] with e he; change 0 < e at he; positivity
  · simpa [hk] using (((K_analytic 0).continuousAt.tendsto.comp right).sub
      (right.div_const 4)).add ((right.pow 3).div_const 192)
  · simpa using right.pow 5
  · have hv := (ht.add_const 4).div ((ht.pow 3).const_mul 320) (by norm_num)
    norm_num at hv
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    simp only [Pi.div_apply]
    have ht' : 0 < t e := by unfold t; positivity
    have hh : t e * (t e-4) = e^2 := by
      unfold t
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]
    field_simp
    rw [show e^4 = (e^2)^2 by ring,← hh]
    ring

theorem lg_lim : Tendsto lg (𝓝[>] 0) (𝓝 (-1/2)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun e => -(2*e^3)/(1-e^2))
    (g' := fun e => 4*e^3)
  · filter_upwards [self_mem_nhdsWithin,right.eventually (gt_mem_nhds zero_lt_one)] with e he hu
    change 0 < e at he
    change e < 1 at hu
    have hd : 0 < 1-e^2 := by nlinarith
    have hv := (hasDerivAt_id' e).pow 2
    convert (((hv.const_sub 1).log hd.ne').add hv) using 1
    simp only [Pi.pow_apply]
    field_simp; ring
  · exact Eventually.of_forall fun e => by simpa using! (hasDerivAt_id' e).pow 4
  · filter_upwards [self_mem_nhdsWithin] with e he; change 0 < e at he; positivity
  · simpa using ((((right.pow 2).const_sub 1).log (by norm_num)).add (right.pow 2))
  · simpa using right.pow 4
  · have hv := (tendsto_const_nhds (x := (-1:ℝ))).div
      (((right.pow 2).const_sub 1).const_mul 2) (by norm_num)
    norm_num at hv
    rw [neg_div]
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    simp only [Pi.div_apply]
    field_simp
    ring

theorem dg_lim : Tendsto dg (𝓝[>] 0) (𝓝 (2/3)) := by
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun e => (2*e^2)/(1-e^2))
    (g' := fun e => 3*e^2)
  · filter_upwards [self_mem_nhdsWithin,right.eventually (gt_mem_nhds zero_lt_one)] with e he hu
    change 0 < e at he
    change e < 1 at hu
    have hd : 0 < 1-e^2 := by nlinarith
    have hv := hasDerivAt_id' e
    convert ((((hv.const_add 1).log (by positivity)).sub
      ((hv.const_sub 1).log (sub_pos.mpr hu).ne')).sub (hv.const_mul 2)) using 1
    have h := sub_pos.mpr hu
    field_simp; ring
  · exact Eventually.of_forall fun e => by simpa using! (hasDerivAt_id' e).pow 3
  · filter_upwards [self_mem_nhdsWithin] with e he; change 0 < e at he; positivity
  · simpa using ((((right.const_add 1).log (by norm_num)).sub
      ((right.const_sub 1).log (by norm_num))).sub (right.const_mul 2))
  · simpa using right.pow 3
  · have hv := (tendsto_const_nhds (x := (2:ℝ))).div
      (((right.pow 2).const_sub 1).const_mul 3) (by norm_num)
    norm_num at hv
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    simp only [Pi.div_apply]
    field_simp

theorem split (he : 0 < e) (hz : 0 < z) :
    (1-z)^2-e^2/4+v e z*(2*Real.log z+Real.log (1-u e z^2))+
      e/2*(Real.log (1+u e z)-Real.log (1-u e z))-e*K e =
        v e z*p z + e^4*W e z := by
  unfold p W kg lg dg u v τ
  field_simp
  ring

theorem frame (he : 0 < e) (hx : 0 < x) (hz : z = 1/(1+x)+e/2) :
    threshold e x - e/2 = v e z ∧ excess e x = (1-z)^2-e^2/4 ∧
    Real.log (x/threshold e x) = -(2*Real.log z+Real.log (1-u e z^2)) ∧
    balance e x = v e z*p z + e^4*W e z := by
  have hp : 0 < z := by rw [hz]; positivity
  have h₁ : z*(1-u e z) = 1/(1+x) := by unfold u; field_simp; rw [hz]; field_simp; ring
  have h₂ : z*(1+u e z) = 1/(1+x)+e := by unfold u; field_simp; rw [hz]; field_simp; ring
  have hm : 0 < 1-u e z := pos_of_mul_pos_right (h₁.symm ▸ (by positivity : 0 < 1/(1+x))) hp.le
  have hu : 0 < 1+u e z := by unfold u; positivity
  have ht : threshold e x-e/2 = v e z := by rw [hz]; unfold threshold v τ; field_simp; ring
  have hj : excess e x = (1-z)^2-e^2/4 := by rw [hz]; unfold excess threshold; field_simp; ring
  have hh : x/threshold e x = (z*(1-u e z)*(z*(1+u e z)))⁻¹ := by
    rw [h₁,h₂]; unfold threshold
    have : 0 < x/(1+x)^2+e*x/(1+x) := by positivity
    field_simp
  have hi : Real.log (x/threshold e x) = -(2*Real.log z+Real.log (1-u e z^2)) := by
    rw [hh,Real.log_inv,Real.log_mul (mul_pos hp hm).ne' (mul_pos hp hu).ne',
      Real.log_mul hp.ne' hm.ne',Real.log_mul hp.ne' hu.ne',
      show 1-u e z^2 = (1-u e z)*(1+u e z) by ring,Real.log_mul hm.ne' hu.ne']
    ring
  have hk : Real.log (1+x) = -Real.log z-Real.log (1-u e z) := by
    rw [← neg_add',← Real.log_mul hp.ne' hm.ne',h₁,Real.log_div one_ne_zero (by positivity)]
    simp
  refine ⟨ht,hj,hi,?_⟩
  rw [← split he hp,balance,hk,hj,hi,show threshold e x = v e z+e/2 by linarith,
    show 1-u e z^2 = (1-u e z)*(1+u e z) by ring,Real.log_mul hm.ne' hu.ne']
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

/-! ## Centered -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

def base (x : ℝ) := 1/(1+x)
def t (x : ℝ) := x/(1+x)^2
def center (f : ℝ → ℝ) (e : ℝ) := base (f e)+e/2
def c (x : ℝ) := A (base x)/x
def b (e : ℝ) := 1/(2+Real.sqrt (4+e^2))
def rateCoeff (x : ℝ) := 1/(4*t x)*(1/(4*t x)-1/16)

structure Curve (x : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < x
  root : x = 2*Real.log (1+x)
  cont : Tendsto f (𝓝[>] 0) (𝓝 x)
  along : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < f e ∧ balance e (f e) = 0

variable {x : ℝ} {f : ℝ → ℝ}

theorem base_pos (h : 0 < x) : 0 < base x := by unfold base; positivity
theorem base_half (h : 0 < x) (hr : x = 2*Real.log (1+x)) : base x < 1/2 := by
  unfold base
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [root_gt_one h hr]

theorem tau_base (h : 0 < x) : τ (base x) = t x := by unfold τ base t; field_simp; ring
theorem t_pos (h : 0 < x) : 0 < t x := by unfold t; positivity

theorem Curve.center_lim (h : Curve x f) :
    Tendsto (center f) (𝓝[>] 0) (𝓝 (base x)) := by
  have := h.pos
  unfold center
  simpa [base] using! ((tendsto_const_nhds (x := (1:ℝ))).div
    (h.cont.const_add 1) (by positivity)).add (right.div_const 2)

theorem Curve.v_lim (h : Curve x f) :
    Tendsto (fun e => v e (center f e)) (𝓝[>] 0) (𝓝 (t x)) := by
  rw [← tau_base h.pos]
  simpa [v,τ] using ((h.center_lim.mul (h.center_lim.const_sub 1)).add ((right.pow 2).div_const 4))

theorem Curve.u_lim (h : Curve x f) :
    Tendsto (fun e => u e (center f e)) (𝓝[>] 0) (𝓝[>] 0) := by
  have hv := base_pos h.pos
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa [u] using! right.div (h.center_lim.const_mul 2) (by positivity),?_⟩
  filter_upwards [self_mem_nhdsWithin,h.center_lim.eventually (lt_mem_nhds hv)] with e he hz
  change 0 < e at he
  change 0 < u e (center f e)
  unfold u; positivity

theorem Curve.W_lim (h : Curve x f) :
    Tendsto (fun e => W e (center f e)) (𝓝[>] 0) (𝓝 (A (base x))) := by
  have hz := base_pos h.pos
  have he := h.center_lim
  have h₁ := (tendsto_const_nhds (x := (-1 : ℝ))).div ((he.pow 2).const_mul 16) (by positivity)
  have h₂ := (h.v_lim.mul (lg_lim.comp h.u_lim)).div ((he.pow 4).const_mul 16) (by positivity)
  have h₃ := (dg_lim.comp h.u_lim).div ((he.pow 3).const_mul 16) (by positivity)
  convert (((h₁.add h₂).add h₃).add_const (1/192)).sub ((right.pow 2).mul kg_lim) using 1 <;> try rfl
  rw [← tau_base h.pos]
  unfold A τ
  field_simp; ring_nf

theorem Curve.center_fourth (h : Curve x f) :
    Tendsto (fun e => (center f e-base x)/e^4) (𝓝[>] 0)
      (𝓝 (c x/(1-2*base x))) := by
  let z := base x
  have hx := h.pos
  have hz : 0 < z := base_pos hx
  have hu : 0 < 1-2*z := by linarith [show z < 1/2 from base_half hx h.root]
  have hp : p z = 0 := by
    unfold p z base
    rw [one_div_one_div,Real.log_div one_ne_zero (by positivity),Real.log_one]
    linarith [h.root]
  have hd : HasDerivAt p (-(1-2*z)/z^2) z := by
    have hi := hasDerivAt_id' z
    convert ((((hasDerivAt_const z (1:ℝ)).div hi hz.ne').sub_const 1).add
      ((hi.log hz.ne').const_mul 2)) using 1 <;> try rfl
    field_simp; ring
  have hs := (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp h.center_lim
  change Tendsto (fun e => dslope p z (center f e)) _ (𝓝 (dslope p z z)) at hs
  rw [dslope_same,hd.deriv] at hs
  have hh := h.v_lim.mul hs
  have hn : t x * (-(1-2*z)/z^2) ≠ 0 :=
    mul_ne_zero (t_pos hx).ne' (div_ne_zero (neg_ne_zero.mpr hu.ne') (pow_ne_zero 2 hz.ne'))
  have hw := h.W_lim.neg.div hh hn
  have heq : -A (base x)/(t x * (-(1-2*z)/z^2)) = c x/(1-2*base x) := by
    rw [show t x = x*z^2 by unfold t z base; field_simp]
    change -A z/(x*z^2*(-(1-2*z)/z^2)) = A z/x/(1-2*z)
    field_simp
  rw [heq] at hw
  refine hw.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.along,hh.eventually (eventually_ne_nhds hn)]
    with e he ha hv
  change 0 < e at he
  have hb := (frame he ha.1 (show center f e = _ from rfl)).2.2.2
  rw [ha.2] at hb
  have hr := sub_smul_dslope p z (center f e)
  rw [smul_eq_mul,hp,sub_zero] at hr
  simp only [Pi.div_apply]
  rw [div_eq_div_iff hv (by positivity)]
  linear_combination hb - v e (center f e)*hr

theorem Curve.center_sq (h : Curve x f) :
    Tendsto (fun e => (center f e-base x)/e^2) (𝓝[>] 0) (𝓝 0) := by
  have hu := h.center_fourth.mul (right.pow 2)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  field_simp

theorem Curve.tau_fourth (h : Curve x f) :
    Tendsto (fun e => (τ (center f e)-t x)/e^4) (𝓝[>] 0) (𝓝 (c x)) := by
  have hu := h.center_fourth.mul ((h.center_lim.const_sub 1).sub_const (base x))
  rw [show 1-base x-base x=1-2*base x by ring,div_mul_cancel₀ _
    (show 1-2*base x ≠ 0 by linarith [base_half h.pos h.root])] at hu
  refine hu.congr ?_
  intro e
  rw [← tau_base h.pos]
  unfold τ; ring

theorem b_lim : Tendsto b (𝓝[>] 0) (𝓝 (1/4)) := by
  have hb : ContinuousAt b 0 := by unfold b; fun_prop (disch := positivity)
  have h0 : b 0 = 1/4 := by norm_num [b,show Real.sqrt (4:ℝ) = 2 from (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)]
  rw [← h0]; exact hb.continuousWithinAt.tendsto

theorem b_second : Tendsto (fun e => (b e-1/4)/e^2) (𝓝[>] 0) (𝓝 (-1/64)) := by
  have hv := ((b_lim.pow 2).neg.div_const 4)
  norm_num at hv
  rw [neg_div]
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  change 0 < e at he
  unfold b
  field_simp
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]

def D (f : ℝ → ℝ) (e : ℝ) := cost e + excess e (f e)
def I (f : ℝ → ℝ) (e : ℝ) := Real.log (f e/threshold e (f e))

theorem Curve.D_second (h : Curve x f) :
    Tendsto (fun e => (D f e-(1-base x)^2)/e^2) (𝓝[>] 0) (𝓝 0) := by
  have hv := (b_lim.sub_const (1/4)).add (h.center_sq.mul
    ((h.center_lim.add_const (base x)).sub_const 2))
  rw [sub_self,zero_mul,add_zero] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.along] with e he ha
  change 0 < e at he
  rw [D,(frame he ha.1 (show center f e = _ from rfl)).2.1,cost_eq]
  unfold b; field_simp; ring

theorem Curve.I_second (h : Curve x f) :
    Tendsto (fun e => (I f e-x)/e^2) (𝓝[>] 0) (𝓝 (1/(4*base x^2))) := by
  have hx := h.pos
  have hz := base_pos hx
  have hd := ((analyticAt_id.log hz).dslope (base x)).continuousAt.tendsto.comp h.center_lim
  have hv := (h.center_sq.mul hd).const_mul (-2)
  have hu := (tendsto_const_nhds (x := (1:ℝ))).div
    ((h.center_lim.pow 2).const_mul 4) (by positivity)
  have hw := ((right.pow 2).mul (lg_lim.comp h.u_lim)).div
    ((h.center_lim.pow 4).const_mul 16) (by positivity)
  have hh := (hv.add hu).sub hw
  simp only [zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.along] with e he ha
  change 0 < e at he
  have hz' : 0 < center f e := by unfold center; exact add_pos (base_pos ha.1) (by positivity)
  have hq := sub_smul_dslope Real.log (base x) (center f e)
  have h0 : Real.log (base x) = -x/2 := by
    rw [base,Real.log_div one_ne_zero (by positivity),Real.log_one]; linarith [h.root]
  rw [smul_eq_mul,h0] at hq
  rw [I,(frame he ha.1 (show center f e = _ from rfl)).2.2.1]
  dsimp
  unfold lg
  have hu' : 0 < u e (center f e) := by unfold u; positivity
  rw [show Real.log (center f e) = _ from sub_eq_iff_eq_add.mp hq.symm]
  unfold u
  field_simp
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

/-! ## Scaling -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

variable {x : ℝ} {f g : ℝ → ℝ}

theorem Curve.slope_second (h : Curve x f) :
    Tendsto (fun e => (slope e (f e)-1/(4*t x))/e^2) (𝓝[>] 0) (𝓝 (rateCoeff x)) := by
  have hx := h.pos
  have hz := base_pos hx
  have h1 : 0 < 1-base x := by linarith [base_half hx h.root]
  have ht := t_pos hx
  have hd : Tendsto (D f) (𝓝[>] 0) (𝓝 ((1-base x)^2)) := by
    have hu := (h.D_second.mul (right.pow 2)).add_const ((1-base x)^2)
    rw [zero_mul,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]
  have hi : Tendsto (I f) (𝓝[>] 0) (𝓝 x) := by
    have hu := (h.I_second.mul (right.pow 2)).add_const x
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]
  have hv := (((b_second.mul hi).add (h.I_second.const_mul (1/4))).sub
    (h.D_second.const_mul (1/(4*t x)))).div hd (by positivity)
  have hu : (-1/64*x+1/4*(1/(4*base x^2))-1/(4*t x)*0)/(1-base x)^2 = rateCoeff x := by
    rw [show 1-base x = x/(1+x) by unfold base; field_simp; ring]
    unfold rateCoeff t base; field_simp; ring
  rw [hu] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hd.eventually (lt_mem_nhds (by positivity : 0 < (1-base x)^2))]
    with e he hd'
  change 0 < e at he
  change 0 < D f e at hd'
  have hh : slope e (f e) = b e / D f e * I f e := rfl
  simp only [Pi.div_apply]
  rw [hh,show (1-base x)^2 = x*t x by unfold base t; field_simp; ring]
  field_simp; ring

def C (x : ℝ) := 2*Real.sqrt (t x)
def E₃ (x : ℝ) := (t x/4-1)*Real.sqrt (t x)
def c₃ (x : ℝ) := C x/4-C x^3/192
def c₅ (x : ℝ) := E₃ x^2/(4*C x)-C x^5/2560-c x*C x^3

theorem C_pos (hx : 0 < x) : 0 < C x := mul_pos (by norm_num) (Real.sqrt_pos.mpr (t_pos hx))
theorem C_sq (hx : 0 < x) : C x^2 = 4*t x := by
  rw [C,mul_pow,Real.sq_sqrt (t_pos hx).le]; ring

structure Scale (x : ℝ) (f g : ℝ → ℝ) : Prop extends Curve x f where
  small : Tendsto g (𝓝[>] 0) (𝓝[>] 0)
  output : ∀ᶠ s in 𝓝[>] (0:ℝ), rate (g s) (f (g s)) = s^2

theorem scale_exists (hx : 0 < x) (hr : x = 2*Real.log (1+x)) :
    ∃ f g, Scale x f g := by
  obtain ⟨f,hf,hf0,hu,ha⟩ := local_reflection hx hr
  obtain ⟨h,g,_,hh,hh0,hg,hg0,_,he⟩ := candidate_analytic hx hr
  have hgt : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    simpa [hg0] using! hg.continuousAt.tendsto.comp right
  have hht : Tendsto h (𝓝 0) (𝓝 x) := by simpa [hh0] using hh.continuousAt.tendsto
  have hv := he.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  refine ⟨f,g,⟨⟨hx,hr,by simpa [hf0] using! hf.continuousAt.tendsto.comp right,?_⟩,?_,?_⟩⟩
  · filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with e he using ⟨he.1,he.2.1⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨hgt,?_⟩
    filter_upwards [self_mem_nhdsWithin,hv] with s hs ht using (ht.2 hs).1
  · filter_upwards [self_mem_nhdsWithin,hv,(hgt.prodMk_nhds (hht.comp hgt)).eventually hu]
      with s hs ht hu
    obtain ⟨_,_,hb,hr,_⟩ := ht.2 hs
    rw [← hu hb]; exact hr

theorem Scale.g_pos (h : Scale x f g) : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < g s :=
  h.small.eventually self_mem_nhdsWithin

theorem Scale.linear (h : Scale x f g) :
    Tendsto (fun s => g s/s) (𝓝[>] 0) (𝓝 (C x)) := by
  have hx := h.toCurve.pos
  have ht := t_pos hx
  have hv : Tendsto (fun e => slope e (f e)) (𝓝[>] 0) (𝓝 (1/(4*t x))) := by
    have hu := (h.slope_second.mul (right.pow 2)).add_const (1/(4*t x))
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hu
    refine hu.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    change 0 < e at he
    rw [div_mul_cancel₀ _ (by positivity),sub_add_cancel]
  have hu := ((hv.comp h.small).inv₀ (by positivity)).sqrt
  rw [one_div,inv_inv,← C_sq hx,Real.sqrt_sq (C_pos hx).le] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.output,h.g_pos] with s hs ho hg
  change 0 < s at hs
  rw [rate_eq] at ho
  dsimp
  rw [show (slope (g s) (f (g s)))⁻¹ = (g s/s)^2 by
    rw [show slope _ _ = _ from (eq_div_iff (by positivity : g s^2 ≠ 0)).mpr
      ((mul_comm _ _).trans ho)]
    field_simp,Real.sqrt_sq (by positivity)]

theorem Scale.cubic (h : Scale x f g) :
    Tendsto (fun s => (g s-C x*s)/s^3) (𝓝[>] 0) (𝓝 (E₃ x)) := by
  have hx := h.toCurve.pos
  have ht := t_pos hx
  have hc := C_pos hx
  have hv := (((h.slope_second.comp h.small).mul (h.linear.pow 4)).const_mul
    (-(C x)^2)).div (h.linear.add_const (C x)) (by positivity)
  have hu : -(C x)^2*(rateCoeff x*C x^4)/(C x+C x) = E₃ x := by
    rw [show C x^4 = (C x^2)^2 by ring,C_sq hx,rateCoeff,E₃]
    unfold C
    field_simp
    rw [Real.sq_sqrt ht.le]
    ring
  rw [hu] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.output,h.g_pos] with s hs ho hg
  change 0 < s at hs
  rw [rate_eq] at ho
  dsimp
  rw [← C_sq hx,show slope _ _ = _ from (eq_div_iff (by positivity : g s^2 ≠ 0)).mpr
    ((mul_comm _ _).trans ho)]
  field_simp; ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

/-! ## Puiseux -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin

variable {x : ℝ} {f g : ℝ → ℝ}

theorem Scale.value (h : Scale x f g) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), optimum (s^2) + s^2/2 =
      K (g s)+(τ (center f (g s))+(g s)^2/4)*s^2/g s := by
  have hv := ((right.prodMk_nhds h.cont).eventually (eventually_interior h.pos h.root))
  filter_upwards [h.small.eventually hv,h.small.eventually h.along,h.g_pos,h.output]
    with s hi ha hg ho
  have he : Interior (g s) (f (g s)) := hi hg
  have hu := (candidate_max he ha.2).csSup_eq
  have hs := shifted_eq hg.ne' ha.2 (add_pos (cost_pos hg) he.mass).ne'
  rw [ho] at hu hs
  rw [optimum,hu,← hs,shifted,(frame hg ha.1 (show center f (g s) = _ from rfl)).1,v]
  rw [rate_eq] at ho
  rw [← ho]
  field_simp

theorem Scale.fifth (h : Scale x f g) :
    Tendsto (fun s => (optimum (s^2)+s^2/2-C x*s/2-c₃ x*s^3)/s^5)
      (𝓝[>] 0) (𝓝 (-c₅ x)) := by
  have hx := h.pos
  have hs := h.linear
  have hu := (h.cubic.pow 2).div (hs.const_mul 4) (by have := C_pos hx; positivity)
  have hv := (h.cubic.mul (((hs.pow 2).add (hs.mul_const (C x))).add_const (C x^2))).div_const 192
  have hk := (kg_lim.comp h.small).mul (hs.pow 5)
  have ht := (h.tau_fourth.comp h.small).mul (hs.pow 3)
  have hh := (((hu.sub hv).add hk).add (h.cubic.div_const 4)).add ht
  have hd : E₃ x = C x^3/32-C x/2 := by
    rw [pow_succ,C_sq hx]
    unfold E₃ C
    ring
  have heq : E₃ x^2/(4*C x)-E₃ x*(C x^2+C x*C x+C x^2)/192+
      1/2560*C x^5+E₃ x/4+c x*C x^3 = -c₅ x := by
    have := C_pos hx
    rw [c₅,hd]
    field_simp
    ring
  rw [heq] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.g_pos,h.value] with s hs' hg he
  change 0 < s at hs'
  dsimp
  rw [he,c₃,show t x=C x^2/4 by rw [C_sq hx]; ring]
  unfold kg
  field_simp; ring

theorem factor {n : ℕ} (ha : AnalyticAt ℝ f 0)
    (h : Tendsto (fun s => f s/s^n) (𝓝[>] 0) (𝓝 0)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ s, f s=s^(n+1)*g s := by
  have hzero {m : ℕ} {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0)
      (hv : Tendsto (fun s => u s/s^m) (𝓝[>] 0) (𝓝 0)) : u 0 = 0 := by
    apply tendsto_nhds_unique (hu.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    have hw := hv.mul (right.pow m)
    rw [zero_mul] at hw
    refine hw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 0 < s at hs
    exact div_mul_cancel₀ _ (by positivity)
  induction n generalizing f with
  | zero =>
    refine ⟨dslope f 0,ha.dslope 0,fun s => ?_⟩
    simpa using (sub_smul_dslope_of_zero (hzero ha h) s).symm
  | succ n ih =>
    have hz := hzero ha h
    have he (s : ℝ) : f s = s*dslope f 0 s := by
      simpa using (sub_smul_dslope_of_zero hz s).symm
    obtain ⟨g,hg,hh⟩ := ih (ha.dslope 0) (h.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      rw [he,pow_succ]; field_simp))
    exact ⟨g,hg,fun s => by rw [he,hh,pow_succ]; ring⟩

theorem odd_rem (ha : AnalyticAt ℝ f 0) (ho : ∀ᶠ s in 𝓝 (0:ℝ), f (-s) = -f s)
    (h : Tendsto (fun s => f s/s^5) (𝓝[>] 0) (𝓝 0)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ ∀ s, f s=s^7*g s := by
  obtain ⟨g,hg,he⟩ := factor ha h
  have hn : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝 0) := by simpa using right.neg
  have hu := hg.continuousAt.tendsto.comp hn
  have hv := (hg.continuousAt.tendsto.comp right).neg
  have hz : g 0 = -g 0 := by
    apply tendsto_nhds_unique hu
    refine hv.congr' ?_
    filter_upwards [ho.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hu
    change 0 < s at hu
    rw [he,he,show (-s)^(5+1) = s^(5+1) by ring,← mul_neg] at hs
    exact (mul_left_cancel₀ (by positivity) hs).symm
  have hz' : g 0 = 0 := by linarith
  refine ⟨dslope g 0,hg.dslope 0,fun s => ?_⟩
  have hh : g s = s*dslope g 0 s := by simpa using (sub_smul_dslope_of_zero hz' s).symm
  rw [he,hh]; ring

def first (x : ℝ) := Real.sqrt (t x / scale)
def third (x : ℝ) := (1/2-t x/24)*Real.sqrt (scale*t x)
def fifth (x : ℝ) := c₅ x * (Real.sqrt scale)^3

theorem expansion (hx : 0 < x) (hr : x = 2*Real.log (1+x)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), price (s^2) =
        first x*s-s^2/2+third x*s^3-fifth x*s^5+s^7*g s := by
  obtain ⟨f,g,h⟩ := scale_exists hx hr
  obtain ⟨U,ha,hu⟩ := variational_odd
  let R (s : ℝ) := U s-C x*s/2-c₃ x*s^3+c₅ x*s^5
  have hR : AnalyticAt ℝ R 0 := by
    unfold R
    fun_prop
  have ho : ∀ᶠ s in 𝓝 (0:ℝ), R (-s) = -R s := by
    filter_upwards [hu] with s hs
    unfold R; rw [hs.1]; ring
  have hv := h.fifth.add_const (c₅ x)
  rw [neg_add_cancel] at hv
  have ht : Tendsto (fun s => R s / s^5) (𝓝[>] 0) (𝓝 0) := by
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with s hs he
    change 0 < s at hs
    unfold R
    rw [optimum,(he.2 hs).1.csSup_eq]
    field_simp; ring
  obtain ⟨G,hG,hg⟩ := odd_rem hR ho ht
  let w := Real.sqrt scale
  have hw : 0 < w := Real.sqrt_pos.mpr scale_pos
  have hw2 : w^2 = scale := Real.sq_sqrt scale_pos.le
  have hs : Tendsto (fun s : ℝ => w*s) (𝓝[>] 0) (𝓝 0) := by simpa using right.const_mul w
  refine ⟨fun s => w^5*G (w*s),analyticAt_const.mul
    (hG.comp_of_eq ((analyticAt_const (v:=w)).mul analyticAt_id) (by simp)),?_⟩
  filter_upwards [self_mem_nhdsWithin,hs.eventually hu] with s hs' he
  change 0 < s at hs'
  have htt := t_pos hx
  have h₁ : first x = C x/(2*w) := by rw [first,C,Real.sqrt_div htt.le]; unfold w; ring
  have h₃ : third x = c₃ x*w := by
    rw [third,c₃,pow_succ,C_sq hx,Real.sqrt_mul scale_pos.le]
    unfold C w; ring
  have hh := hg (w*s)
  unfold R at hh
  have hj := (he.2 (mul_pos hw hs')).1.csSup_eq
  rw [price,optimum,← hw2,← mul_pow,hj,h₁,h₃,fifth]
  change _ = _ - c₅ x*w^3*s^5 + _
  field_simp
  linear_combination 2*hh

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Origin
