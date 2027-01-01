import InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport.HighRate

namespace InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
open InfoTheory.PaperProofs.BscFeedbackExactReliabilitySupport
open Filter Topology Set
noncomputable section
namespace Low

lemma support (x y : ℝ) : logCosh x + (y-x)*Real.tanh x ≤ logCosh y := by
  rcases lt_trichotomy x y with h|rfl|h
  · have hh := convexOn_logCosh.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) h
      (hasDerivAt_logCosh x)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp
  · have hh := convexOn_logCosh.slope_le_of_hasDerivAt (mem_univ _) (mem_univ _) h
      (hasDerivAt_logCosh x)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith

lemma feasible {q ρ s e : ℝ} (hq : 0 < q) (hq' : q < 1/2) (hp : 0 < ρ) :
    F3_bsc q - e < E_cut q ρ s ↔
    logCosh ((2*s-1)*kappa q) < logCosh (kappa q/3) + e*Real.log 2 ∧
    logCosh ((1-s)*kappa q) + ρ*logCosh (s*kappa q/ρ) <
      logCosh (kappa q/3) + e*Real.log 2 := by
  have ha := energy_eq hq hq' s
  unfold energy at ha
  rw [show (1-2*s)*kappa q = -((2*s-1)*kappa q) by ring,
    show logCosh (-((2*s-1)*kappa q)) = logCosh ((2*s-1)*kappa q) by
      unfold logCosh; rw [Real.cosh_neg]] at ha
  have hb : -log2 (B_cut q ρ s) =
      (logCosh (kappa q) - logCosh ((1-s)*kappa q) - ρ*logCosh (s*kappa q/ρ)) / Real.log 2 := by
    rw [B_cut_eq_cosh hq (by linarith) hp s, L_bsc_eq_two_kappa]
    rw [show (1-s)*(2*kappa q)/2=(1-s)*kappa q by ring,
      show s*(2*kappa q)/(2*ρ)=s*kappa q/ρ by field_simp]
    have h : 2 * Real.sqrt ((1-q)*q) = (Real.cosh (kappa q))⁻¹ :=
      eq_inv_of_mul_eq_one_left (two_sqrt_pq_mul_cosh_kappa hq (by linarith))
    rw [h,log2_mul (mul_ne_zero (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne')
      (Real.rpow_pos_of_pos (Real.cosh_pos _) _).ne',
      log2_mul (inv_ne_zero (Real.cosh_pos _).ne') (Real.cosh_pos _).ne', log2_inv,
      log2_rpow (Real.cosh_pos _)]
    unfold log2 logCosh; ring
  have hm : E_cut q ρ s = min (-log2 (A_cut q s)) (-log2 (B_cut q ρ s)) := by
    unfold E_cut
    rcases le_total (A_cut q s) (B_cut q ρ s) with h|h
    · rw [max_eq_right h,min_eq_right (neg_le_neg (log2_le_log2 (A_cut_pos hq (by linarith) _) h))]
    · rw [max_eq_left h,min_eq_left (neg_le_neg (log2_le_log2 (B_cut_pos hq (by linarith) hp _) h))]
  have hl := log2_pos_denom
  rw [hm,lt_min_iff,← ha,hb,F3_bsc_eq_logCosh hq (by linarith)]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> field_simp at * <;> linarith

def slope (q : ℝ) := kappa q * Real.tanh (kappa q/3)
def tau (q : ℝ) := Real.log 2 / (2*slope q)
def scale (q : ℝ) := 4*(kappa q)^2/(27*Real.log 2)

lemma slope_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) : 0 < slope q := by
  have h := kappa_pos hq hq'
  unfold slope
  rw [Real.tanh_eq_sinh_div_cosh]
  exact mul_pos h (div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _))

lemma scale_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) : 0 < scale q := by
  have h := kappa_pos hq hq'
  have hl := log2_pos_denom
  unfold scale; positivity

lemma roots {q e : ℝ} (hq : 0 < q) (hq' : q < 1/2) (he : 0 < e) (hF : e < F3_bsc q) :
    let l := lambda2_bsc q (F3_bsc q-e)
    0 < l ∧ l < 1/3 ∧ 1/3 - tau q*e ≤ l := by
  intro l
  obtain ⟨hl,ha⟩ := lambda2_spec hq hq' (sub_pos.mpr hF)
    ((sub_lt_self _ he).trans (F3_bsc_lt_D_bsc hq hq'))
  refine ⟨hl.1,?_,?_⟩
  · by_contra! h
    have hle := (A_cut_strictAntiOn_left hq hq').antitoneOn
      ⟨by norm_num,by norm_num⟩ ⟨hl.1.le,hl.2.le⟩ h
    rw [ha,A_cut_third hq (by linarith)] at hle
    have h2 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) hle
    rw [log2_two_rpow,log2_two_rpow] at h2
    linarith
  · have hh := energy_eq hq hq' l
    change A_cut q l = _ at ha
    rw [ha,log2_two_rpow,neg_neg,energy,F3_bsc_eq_logCosh hq (by linarith)] at hh
    have hs := slope_pos hq hq'
    have hl' := log2_pos_denom
    field_simp at hh
    rw [tau,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ (by positivity)]
    unfold slope
    linarith [support (kappa q/3) ((1-2*l)*kappa q)]

lemma den_pos {l ρ s : ℝ} (hl : l < 1/3) (hp : 0 < ρ) (hs : 0 < s) (hs' : s ≤ ρ) :
    0 < ρ*(1-l+l^2/s)-l^2 := by
  rw [show ρ*(1-l+l^2/s)-l^2 = ρ*(1-l)+l^2*(ρ/s-1) by field_simp; ring]
  exact add_pos_of_pos_of_nonneg (mul_pos hp (by linarith))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((one_le_div hs).mpr hs')))

/-- At each sufficiently small deficit e, choose ρ = a/e + K,
s = 2/3 + e(t - Be). Strict margins at second order avoid inverting
a parametrized curve. -/
lemma witness {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      ∃ s : ℝ, 2/3 ≤ s ∧ s ≤ min ((scale q+K*e)/e) 1 ∧
      F3_bsc q - e < E_cut q ((scale q+K*e)/e) s := by
  let k := kappa q
  let a := scale q
  let t := tau q
  let d := slope q
  let b := Real.log 2
  have hk : 0 < k := kappa_pos hq hq'
  have ha : 0 < a := scale_pos hq hq'
  have hd : 0 < d := slope_pos hq hq'
  have hb : 0 < b := log2_pos_denom
  have ht : 0 < t := div_pos hb (by positivity)
  have hdt : d*t = b/2 := by change d*(b/(2*d)) = _; field_simp
  have hab : 3*a*b = 4*k^2/9 := by change 3*(4*k^2/(27*b))*b = _; field_simp; ring
  obtain ⟨B,hB⟩ := exists_gt (k^2*t^2/d)
  have hB' := (div_lt_iff₀ hd).mp hB
  let u := fun e : ℝ => t-B*e
  obtain ⟨K,hK⟩ := exists_gt (max 0 ((2*a*(d*B+k^2*t^2/2)+k^2*(4*t/3))/(3*b)))
  obtain ⟨hK0,hK1⟩ := max_lt_iff.mp hK
  have hK' := (div_lt_iff₀ (by positivity : 0 < 3*b)).mp hK1
  refine ⟨K,hK0,?_⟩
  have hgood : ∀ᶠ e in 𝓝 (0:ℝ), e < a ∧ 0 < u e ∧ e*u e < 1/3 ∧
      k^2*(u e)^2 < B*d ∧
      2*(a+K*e)*(d*B+k^2*(u e)^2/2)+k^2*(4*u e/3+e*(u e)^2) < K*(3*b) := by
    have hu : ContinuousAt u 0 := by unfold u; fun_prop
    refine (gt_mem_nhds ha : ∀ᶠ e in 𝓝 (0:ℝ), e < a).and
      ((hu.eventually (lt_mem_nhds (by simpa [u] using ht : 0 < u 0))).and ?_)
    refine Eventually.and ?_ (Eventually.and ?_ ?_)
    · exact (show ContinuousAt (fun e => e*u e) 0 by fun_prop).eventually
        (gt_mem_nhds (by norm_num : (0:ℝ)*u 0 < 1/3))
    · exact (show ContinuousAt (fun e => k^2*(u e)^2) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa [u] using hB' : k^2*(u 0)^2 < B*d))
    · exact (show ContinuousAt (fun e => 2*(a+K*e)*(d*B+k^2*(u e)^2/2)+
        k^2*(4*u e/3+e*(u e)^2)) 0 by fun_prop).eventually
        (gt_mem_nhds (by simpa [u] using hK' :
          2*(a+K*0)*(d*B+k^2*(u 0)^2/2)+k^2*(4*u 0/3+0*(u 0)^2) < K*(3*b)))
  filter_upwards [self_mem_nhdsWithin,hgood.filter_mono nhdsWithin_le_nhds] with e he hh
  change 0 < e at he
  obtain ⟨hea,hu,hu',hm,hn⟩ := hh
  let s := 2/3+e*u e
  let ρ := (a+K*e)/e
  have hs : s ≤ 1 := by unfold s; linarith
  have hp : 0 < ρ := by unfold ρ; positivity
  refine ⟨s,le_add_of_nonneg_right (by positivity),le_min (hs.trans ((one_le_div he).mpr
    (hea.le.trans (le_add_of_nonneg_right (by positivity))))) hs,(feasible hq hq' hp).mpr ?_⟩
  have hdu : d*u e = b/2-d*B*e := by unfold u; linarith
  constructor
  · change logCosh ((2*s-1)*k) < logCosh (k/3) + e*b
    rw [show (2*s-1)*k = k/3+2*e*u e*k by unfold s; ring]
    apply lt_of_le_of_lt (logCosh_add_le _ _)
    change k * Real.tanh (k/3) * u e = _ at hdu
    change k^2*(u e)^2 < B*(k*Real.tanh (k/3)) at hm
    unfold d slope at hdu
    change k * Real.tanh (k/3) * u e = b/2-k*Real.tanh (k/3)*B*e at hdu
    linarith [congrArg (fun x => e*x) hdu,mul_lt_mul_of_pos_left hm (sq_pos_of_pos he)]
  · change logCosh ((1-s)*k) + ρ*logCosh (s*k/ρ) < logCosh (k/3)+e*b
    rw [show (1-s)*k = k/3 + -(e*u e*k) by unfold s; ring]
    apply lt_of_le_of_lt (add_le_add (logCosh_add_le _ _)
      (mul_le_mul_of_nonneg_left (logCosh_le_half_sq _) hp.le))
    rw [show ρ*((s*k/ρ)^2/2) = e*s^2*k^2/(2*(a+K*e)) by unfold ρ; field_simp]
    have heq : -(e*u e*k)*Real.tanh (k/3) = -e*(b/2-d*B*e) := by
      rw [← hdu]; change _ = -e*(k*Real.tanh (k/3)*u e); ring
    rw [heq,← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
    unfold s
    linarith [mul_lt_mul_of_pos_left hn (sq_pos_of_pos he),congrArg (fun x => e*x) hab]

lemma achievable {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ e in 𝓝[>] (0:ℝ),
      2*(F3_bsc q-e)*e/(5*(scale q+K*e)) ≤ R_WC_bsc q (F3_bsc q-e) := by
  obtain ⟨K,hK,hw⟩ := witness hq hq'
  refine ⟨K,hK,?_⟩
  filter_upwards [hw,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (F3_bsc_pos hq hq'))] with e h he hF
  change 0 < e at he
  change e < F3_bsc q at hF
  obtain ⟨s,hs,hs',hE⟩ := h
  let ρ := (scale q+K*e)/e
  let l := lambda2_bsc q (F3_bsc q-e)
  have ha := scale_pos hq hq'
  have hp : 0 < ρ := by unfold ρ; positivity
  have hs0 : 0 < s := by linarith
  have ht := sub_pos.mpr hF
  obtain ⟨hl,hl',_⟩ := roots hq hq' he hF
  have hd := den_pos hl' hp hs0 (hs'.trans (min_le_left _ _))
  have hpos := (stack_bounds hq hq' ht (sub_lt_self _ he)).2.1
  refine le_trans (b := (1-2*l)*(F3_bsc q-e)/(ρ*(1-l+l^2/s)-l^2)) ?_
    (le_csSup ?_ ⟨ρ,s,hp,hs0,hs',hE,rfl⟩)
  · have hl2 : l^2/s ≤ 1/6 := by
      rw [div_le_iff₀ hs0]
      change l < 1/3 at hl'
      change 0 < l at hl
      nlinarith
    have hineq : 2*(1-l+l^2/s) ≤ 5*(1-2*l) := by change l < 1/3 at hl'; linarith
    rw [show scale q+K*e=ρ*e by unfold ρ; field_simp,
      div_le_div_iff₀ (by positivity) hd]
    linarith [mul_le_mul_of_nonneg_left hineq (show 0 ≤ (F3_bsc q-e)*e*ρ by positivity),
      show 0 ≤ (F3_bsc q-e)*e*l^2 by positivity]
  · by_contra hh
    unfold R_WC_bsc at hpos
    rw [Real.sSup_of_not_bddAbove hh] at hpos
    exact lt_irrefl _ hpos

lemma coefficient {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    5*(L_bsc q)^2/(54*F3_bsc q*Real.log 2) = 5*scale q/(2*F3_bsc q) := by
  have hf := F3_bsc_pos hq hq'
  have hl := log2_pos_denom
  rw [L_bsc_eq_two_kappa,scale]; field_simp; ring

lemma deficit {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in 𝓝[>] (0:ℝ),
      0 ≤ F3_bsc q - anytimeReliability q R ∧
      F3_bsc q - anytimeReliability q R ≤ 5*(L_bsc q)^2/(54*F3_bsc q*Real.log 2)*R+c*R^2 := by
  rw [coefficient hq hq']
  obtain ⟨K,hK,hw⟩ := achievable hq hq'
  let F := F3_bsc q
  let a := scale q
  let m := 5*a/(2*F)
  have hF : 0 < F := F3_bsc_pos hq hq'
  have ha : 0 < a := scale_pos hq hq'
  have hm : 0 < m := by unfold m; positivity
  have hfm : 2*F*m = 5*a := by unfold m; field_simp
  obtain ⟨c,hc⟩ := exists_gt ((5*K*m+2*m^2)/(2*F))
  have hc0 := lt_trans (by positivity) hc
  have hc' := (div_lt_iff₀ (by positivity : (0:ℝ)<2*F)).mp hc
  let e := fun R : ℝ => m*R+c*R^2
  have he : Tendsto e (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [e] using (show ContinuousAt e 0 by unfold e; fun_prop).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with R h
      change 0 < R at h
      change 0 < m*R+c*R^2
      positivity
  have hi : ∀ᶠ R in 𝓝 (0:ℝ), 5*K*(m+c*R)+2*(m+c*R)^2 < c*(2*F) := by
    exact (show ContinuousAt (fun R => 5*K*(m+c*R)+2*(m+c*R)^2) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hc' : 5*K*(m+c*0)+2*(m+c*0)^2 < c*(2*F)))
  refine ⟨c,hc0,?_⟩
  filter_upwards [self_mem_nhdsWithin,he.eventually hw,he.eventually self_mem_nhdsWithin,
    (he.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hF),
    hi.filter_mono nhdsWithin_le_nhds] with R hR hl hep heF h
  change 0 < R at hR
  change 0 < e R at hep
  have hrate : R < 2*(F-e R)*e R/(5*(a+K*e R)) := by
    rw [lt_div_iff₀ (by positivity)]
    unfold e
    linarith [mul_lt_mul_of_pos_right h (sq_pos_of_pos hR),congrArg (fun x => R*x) hfm]
  have hcap := (stack_code hq hq' (sub_pos.mpr heF) (sub_lt_self _ hep)).2.2
  have hwit : 0 < F-e R ∧ R < anytimeCapacity q (F-e R) :=
    ⟨sub_pos.mpr heF,hrate.trans_le (hl.trans hcap)⟩
  refine ⟨sub_nonneg.mpr (csSup_le ⟨_,hwit⟩ ?_),?_⟩
  · rintro α ⟨hα,h⟩
    by_contra! hgt
    rw [(thm_zero_rate hq hq').1.2.2 α hgt] at h
    linarith
  · exact sub_le_comm.mpr (le_csSup (anytimeReliability_bddAbove hq hq' hR) hwit)

/-- Supporting lines at k/3 for the cut window and at y for the
perspective term give a bound uniform over the entire feasible set. -/
lemma tangent {q e ρ s y : ℝ} (hq : 0 < q) (hq' : q < 1/2)
    (hp : 0 < ρ) (hE : F3_bsc q-e < E_cut q ρ s) (hy : 0 < y) (hy' : y < kappa q/3) :
    s ≤ 2/3+tau q*e ∧
    (2/3+tau q*e)*kappa q*Real.tanh y - 3*e*Real.log 2/2 ≤
      ρ*(y*Real.tanh y-logCosh y) := by
  obtain ⟨ha,hb⟩ := (feasible hq hq' hp).mp hE
  have hs := slope_pos hq hq'
  have hs' : s ≤ 2/3+tau q*e := by
    rw [← sub_le_iff_le_add', tau, div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold slope
    linarith [support (kappa q/3) ((2*s-1)*kappa q)]
  have hh : StrictMono Real.tanh := strictMono_of_deriv_pos fun z => by
    rw [(hasDerivAt_tanh z).deriv]; exact inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos z))
  have hineq := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs') (kappa_pos hq hq').le)
    (sub_nonneg.mpr (hh hy').le)
  have hτ : tau q * slope q = Real.log 2/2 := by unfold tau; field_simp
  unfold slope at hτ
  have hz := mul_le_mul_of_nonneg_left (support y (s*kappa q/ρ)) hp.le
  rw [mul_add,← mul_assoc,mul_sub,mul_div_cancel₀ _ hp.ne'] at hz
  exact ⟨hs',by linarith [support (kappa q/3) ((1-s)*kappa q),congrArg (fun x => e*x) hτ]⟩

def tilt (q : ℝ) := 9*Real.log 2/(2*kappa q)
def price (q e : ℝ) :=
  ((2/3+tau q*e)*kappa q*(Real.tanh (tilt q*e)/(tilt q*e))*tilt q-3*Real.log 2/2) /
  ((Real.tanh (tilt q*e)/(tilt q*e)-logCosh (tilt q*e)/(tilt q*e)^2)*(tilt q)^2)

lemma price_limit {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (price q) (𝓝[>] 0) (𝓝 (scale q)) ∧
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ ρ s : ℝ, 0 < ρ → F3_bsc q-e < E_cut q ρ s →
      s ≤ 2/3+tau q*e ∧ price q e ≤ ρ*e := by
  have hk := kappa_pos hq hq'
  have hb := log2_pos_denom
  have ht : 0 < tilt q := by unfold tilt; positivity
  have hx : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy : Tendsto (fun e : ℝ => tilt q*e) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.const_mul (tilt q),?_⟩
    filter_upwards [self_mem_nhdsWithin] with e he
    exact mul_pos ht he
  have h1 := tanh_at_zero.comp hy
  have h2 := logCosh_at_zero.comp hy
  have h3 := (h1.sub h2).mul_const ((tilt q)^2)
  have hpos : 0 < (1-1/2)*(tilt q)^2 := by positivity
  constructor
  · have h4 := (((((hx.const_mul (tau q)).const_add (2/3)).mul_const (kappa q)).mul
      h1).mul_const (tilt q)).sub_const (3*Real.log 2/2)
    have hl : ((2/3+tau q*0)*kappa q*1*tilt q-3*Real.log 2/2) /
        ((1-1/2)*(tilt q)^2) = scale q := by unfold tilt scale; field_simp; ring
    rw [← hl]
    exact h4.div h3 hpos.ne'
  · filter_upwards [self_mem_nhdsWithin,h3.eventually (lt_mem_nhds hpos),
      (hy.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds
        (by positivity : 0 < kappa q/3))] with e he hd hy'
    intro ρ s hp hE
    change 0 < e at he
    obtain ⟨hs,h⟩ := tangent hq hq' hp hE (mul_pos ht he) hy'
    refine ⟨hs,(div_le_iff₀ hd).mpr ?_⟩
    simp only [Pi.sub_apply,Function.comp_apply]
    field_simp
    rw [mul_comm (tilt q) e] at h
    linarith

lemma family_lower {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    ∀ᶠ e in 𝓝[>] (0:ℝ),
      (price q e * (1-(2/3+tau q*e)/4)-e)/((1/3+2*tau q*e)*F3_bsc q) ≤
      e/R_WC_bsc q (F3_bsc q-e) := by
  have ht : 0 < tau q := div_pos log2_pos_denom (mul_pos (by norm_num) (slope_pos hq hq'))
  have hF := F3_bsc_pos hq hq'
  filter_upwards [(price_limit hq hq').2,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds hF),mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by positivity : 0 < 1/tau q))] with e h he hef he1
  change 0 < e at he
  change e < F3_bsc q at hef
  change e < 1/tau q at he1
  have hp := (stack_bounds hq hq' (sub_pos.mpr hef) (sub_lt_self _ he)).2.1
  let N := (1/3+2*tau q*e)*F3_bsc q
  let D := price q e * (1-(2/3+tau q*e)/4)-e
  have hn : 0 < N := by unfold N; positivity
  by_cases hd : 0 < D
  · rw [div_le_div_iff₀ hn hp,mul_comm]
    apply (le_div_iff₀ hd).mp
    unfold R_WC_bsc at hp ⊢
    apply csSup_le
    · by_contra hne
      rw [not_nonempty_iff_eq_empty.mp hne,Real.sSup_empty] at hp
      exact lt_irrefl _ hp
    rintro _ ⟨ρ,s,hρ,hs,hs',hE,rfl⟩
    obtain ⟨hsu,hρe⟩ := h ρ s hρ hE
    let l := lambda2_bsc q (F3_bsc q-e)
    obtain ⟨hl,hl',hlb⟩ := roots hq hq' he hef
    have hnum : (1-2*l)*(F3_bsc q-e) ≤ N :=
      mul_le_mul (by change 1/3-tau q*e ≤ l at hlb; linarith) (sub_le_self _ he.le)
        (sub_nonneg.mpr hef.le) (by positivity)
    have hm : 1-(2/3+tau q*e)/4 ≤ 1-l+l^2/s := by
      have heq : l-s/4 ≤ l^2/s := by
        rw [le_div_iff₀ hs]; nlinarith [sq_nonneg (l-s/2)]
      linarith
    have hg : 0 ≤ 1-(2/3+tau q*e)/4 := by linarith [(lt_div_iff₀ ht).mp he1]
    have hle : D ≤ e*(ρ*(1-l+l^2/s)-l^2) := by
      have hl1 : l^2 ≤ 1 := by change 0 < l at hl; change l < 1/3 at hl'; nlinarith
      unfold D
      linarith [mul_le_mul hρe hm hg (mul_pos hρ he).le,mul_le_mul_of_nonneg_left hl1 he.le]
    rw [div_le_div_iff₀ (den_pos hl' hρ hs (hs'.trans (min_le_left _ _))) hd]
    exact (mul_le_mul_of_nonneg_right hnum hd.le).trans
      ((mul_le_mul_of_nonneg_left hle hn.le).trans_eq (by ring))
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hd) hn.le).trans (div_pos he hp).le

lemma exact_limit {q : ℝ} (hq : 0 < q) (hq' : q < 1/2) :
    Tendsto (fun θ => (F3_bsc q-θ)/R_WC_bsc q θ) (𝓝[<] (F3_bsc q))
      (𝓝 (5*(L_bsc q)^2/(54*F3_bsc q*Real.log 2))) := by
  rw [coefficient hq hq']
  obtain ⟨K,hK,hw⟩ := achievable hq hq'
  have hF := F3_bsc_pos hq hq'
  have ha := scale_pos hq hq'
  have hx : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun θ => F3_bsc q-θ) (𝓝[<] (F3_bsc q)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! ((continuousAt_id (x := F3_bsc q)).tendsto.const_sub
        (F3_bsc q)).mono_left (nhdsWithin_le_nhds (s := Iio (F3_bsc q)))
    · filter_upwards [self_mem_nhdsWithin] with θ h
      exact sub_pos.mpr (show θ < F3_bsc q from h)
  have hu : Tendsto (fun e => 5*(scale q+K*e)/(2*(F3_bsc q-e))) (𝓝[>] 0)
      (𝓝 (5*scale q/(2*F3_bsc q))) := by
    simpa using! (((hx.const_mul K).const_add (scale q)).const_mul 5).div
      ((hx.const_sub (F3_bsc q)).const_mul 2) (by simpa using (mul_pos (by norm_num : (0:ℝ)<2) hF).ne')
  have hl : Tendsto (fun e => (price q e * (1-(2/3+tau q*e)/4)-e)/
      ((1/3+2*tau q*e)*F3_bsc q)) (𝓝[>] 0) (𝓝 (5*scale q/(2*F3_bsc q))) := by
    have hh := (((price_limit hq hq').1.mul ((((hx.const_mul (tau q)).const_add
      (2/3)).div_const 4).const_sub 1)).sub hx).div
      (((hx.const_mul (2*tau q)).const_add (1/3)).mul_const (F3_bsc q)) (by simp; positivity)
    convert hh using 1 <;> try rfl
    congr 1
    field_simp
    <;> ring
  have h : Tendsto (fun e => e/R_WC_bsc q (F3_bsc q-e)) (𝓝[>] 0)
      (𝓝 (5*scale q/(2*F3_bsc q))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (family_lower hq hq') ?_
    filter_upwards [hw,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hF)]
      with e hh he' heF
    change 0 < e at he'
    change e < F3_bsc q at heF
    have hp := (stack_bounds hq hq' (sub_pos.mpr heF) (sub_lt_self _ he')).2.1
    rw [div_le_div_iff₀ hp (mul_pos (by norm_num) (sub_pos.mpr heF))]
    linarith [(div_le_iff₀ (by positivity : 0 < 5*(scale q+K*e))).mp hh]
  simpa only [Function.comp_def,sub_sub_cancel] using h.comp he

end Low
end
end InfoTheory.PaperProofs.AnytimeBscFeedbackCapacitySupport
