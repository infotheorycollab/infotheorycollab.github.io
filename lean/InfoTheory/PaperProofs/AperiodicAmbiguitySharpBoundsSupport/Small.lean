module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Taylor

/-! Two-sided root squeeze with an explicit O(α²) error in Kcrit.
The residual scaled by α³ extends polynomially to the origin. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Filter Set
open scoped Topology

def scale (d a : ℝ) := 3/2*(1+a+37*a^2/60+d*a^3)
def argument (d a : ℝ) := a*scale d a
def factor (d a : ℝ) := scale d a*(6-9*a+6*a^2-4*a^3/3)-4*a*(3-a)

def upR (a : ℝ) :=
  3*a^15/2240 -
    61*a^14/22400 +
    1159*a^13/448000 -
    7289*a^12/1440000 -
    468010079*a^11/9676800000 +
    92484691*a^10/921600000 -
    1492194631*a^9/12902400000 +
    293312599*a^8/2150400000 +
    18775361*a^7/53760000 -
    9069811*a^6/7680000 +
    35726611*a^5/20160000 -
    64019*a^4/42000 -
    67583*a^3/168000 +
    168213*a^2/44800 -
    56327*a/6400 +
    30339/4480

set_option maxHeartbeats 800000 in
theorem upR_eq (a : ℝ) :
    -(3-2*a)^2*c4 (argument (1) a) + factor (1) a*s6 (argument (1) a) =
      a^3*upR a := by
  unfold upR argument factor scale s6 c4 s4
  ring

def downR (a : ℝ) :=
  3*a^11/160 -
    471*a^10/3200 +
    24589*a^9/64000 -
    3929473*a^8/11520000 +
    660041*a^7/3840000 -
    5387447*a^6/3072000 +
    13236433*a^5/2880000 -
    108799*a^4/30720 -
    10573*a^3/48000 -
    55407*a^2/12800 +
    11021*a/800 -
    1431/128

set_option maxHeartbeats 800000 in
theorem downR_eq (a : ℝ) :
    -(3-2*a)^2*c6 (argument (-1) a) + factor (-1) a*s4 (argument (-1) a) =
      a^3*downR a := by
  unfold downR argument factor scale c6 c4 s4
  ring

theorem scale_near (d : ℝ) : ∀ᶠ a in 𝓝[>] (0:ℝ),
    √(argument d a) ∈ Ioo 0 π ∧ 0 < factor d a := by
  have hs : Continuous (scale d) := by unfold scale;fun_prop
  have ha : Continuous (argument d) := by unfold argument;fun_prop
  have hf : Continuous (factor d) := by unfold factor;fun_prop
  have h₁ := hs.continuousAt.eventually (lt_mem_nhds (show 0 < scale d 0 by norm_num [scale]))
  have h₂ := ha.continuousAt.eventually (gt_mem_nhds (show argument d 0 < π^2 by
    simp [argument];positivity))
  have h₃ := hf.continuousAt.eventually (lt_mem_nhds (show 0 < factor d 0 by norm_num [factor,scale]))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds,h₃.filter_mono nhdsWithin_le_nhds] with a ha h₁ h₂ h₃
  have hp : 0 < argument d a := mul_pos ha h₁
  exact ⟨⟨sqrt_pos.mpr hp,(sqrt_lt' pi_pos).mpr h₂⟩,h₃⟩

theorem scale_eval {a d : ℝ} (ha : 0 < a) (hx : 0 < √(argument d a)) :
    evenEq 3 a √(argument d a) = -(3-2*a)^2*cos √(argument d a) +
      factor d a*(sin √(argument d a)/√(argument d a)) := by
  rw [← E_eq 3 a hx,E,sinc_of_ne_zero hx.ne',sq_sqrt (sqrt_pos.mp hx).le]
  have he : argument d a * coeff 3 a - 4*a*(3-a) = factor d a := by
    unfold argument coeff factor
    field_simp
    ring
  rw [he]

theorem small_signs : ∀ᶠ a in 𝓝[>] (0:ℝ),
    evenEq 3 a √(argument (-1) a) < 0 ∧ 0 < evenEq 3 a √(argument 1 a) := by
  have hl : Continuous downR := by unfold downR;fun_prop
  have hr : Continuous upR := by unfold upR;fun_prop
  have h₁ := hl.continuousAt.eventually (gt_mem_nhds (show downR 0 < 0 by norm_num [downR]))
  have h₂ := hr.continuousAt.eventually (lt_mem_nhds (show 0 < upR 0 by norm_num [upR]))
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds,
    h₂.filter_mono nhdsWithin_le_nhds,scale_near (-1),scale_near 1] with a ha hl hr hx hy
  change 0 < a at ha
  rw [scale_eval ha hx.1.1,scale_eval ha hy.1.1]
  constructor
  · apply lt_of_le_of_lt _ (show -(3-2*a)^2*c6 (argument (-1) a)+
        factor (-1) a*s4 (argument (-1) a) < 0 by
          rw [downR_eq]; exact mul_neg_of_pos_of_neg (by positivity) hl)
    have h := hx.1.1
    have hc := cos_lower6 h.le
    have hs := sin_upper h.le
    rw [sq_sqrt (sqrt_pos.mp h).le] at hc hs
    exact add_le_add (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ h).mpr (by rw [mul_comm]; exact hs)) hx.2.le)
  apply lt_of_lt_of_le (show 0 < -(3-2*a)^2*c4 (argument 1 a)+
      factor 1 a*s6 (argument 1 a) by rw [upR_eq];exact mul_pos (by positivity) hr)
  have h := hy.1.1
  have hc := cos_upper h.le
  have hs := sin_lower7 h.le
  rw [sq_sqrt (sqrt_pos.mp h).le] at hc hs
  exact add_le_add (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ h).mpr (by rw [mul_comm]; exact hs)) hy.2.le)

theorem small_alpha : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ u ∈ Ioo 0 π, evenEq 3 a u = 0 →
    |2*u^2/(3*a^2) - (1/a+1+37/60*a)| ≤ a^2 := by
  filter_upwards [self_mem_nhdsWithin,small_signs,scale_near (-1),scale_near 1,
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ a in 𝓝 (0:ℝ), a < 1).filter_mono
      nhdsWithin_le_nhds] with a ha hs hx hy ha'
  change 0 < a at ha
  intro u hu he
  have hb : 2*a < 3 := by linarith
  obtain ⟨v,hv,hv',h⟩ := even_root ha hb
  have hh := value_inj ha hb hu.1 hv.1 ((leading_even ha hb hu he).unique (leading_even ha hb hv hv'))
  subst v
  have hl := (h _ hx.1).1.mp hs.1
  have hr := (h _ hy.1).2.mp hs.2
  have h₁ := pow_lt_pow_left₀ hl hx.1.1.le (by decide : 2 ≠ 0)
  have h₂ := pow_lt_pow_left₀ hr hu.1.le (by decide : 2 ≠ 0)
  rw [sq_sqrt (sqrt_pos.mp hx.1.1).le] at h₁
  rw [sq_sqrt (sqrt_pos.mp hy.1.1).le] at h₂
  unfold argument scale at h₁ h₂
  rw [abs_le]
  constructor <;> field_simp <;> linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
