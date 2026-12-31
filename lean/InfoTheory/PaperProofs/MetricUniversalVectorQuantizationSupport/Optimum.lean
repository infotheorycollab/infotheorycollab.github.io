module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Rate
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Semicontinuity.Defs

@[expose] public section
noncomputable section

/-! ## Optimum -/

/-! ## Envelope -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def dual (m : ℝ) := K (parameter m)
def alpha (m : ℝ) := 1 / parameter m
def level (m : ℝ) := m * parameter m
def jet (m : ℝ) := Real.log (high m / level m) /
  (cost (parameter m) + excess (parameter m) (high m))
def weight (m : ℝ) := cost (parameter m) /
  (cost (parameter m) + excess (parameter m) (high m))

theorem level_eq {m : ℝ} (hm : 1 < m) :
    level m = threshold (parameter m) (high m) :=
  (threshold_eps hm (admissible hm).upper).symm

theorem level_pos {m : ℝ} (hm : 1 < m) : 0 < level m := by
  rw [level_eq hm]
  exact (admissible hm).epsilon.trans (admissible hm).larger

theorem jet_pos {m : ℝ} (hm : 1 < m) : 0 < jet m := by
  have h := admissible hm
  have hx := h.upper
  have ht : level m < high m := by
    rw [level_eq hm]
    exact (sub_pos.mp h.mass).trans (div_lt_self hx (by linarith))
  exact div_pos (Real.log_pos ((one_lt_div (level_pos hm)).2 ht))
    (add_pos (cost_pos h.epsilon) h.mass)

theorem budget_eq {m : ℝ} (hm : 1 < m) : budget m = cost (parameter m) * jet m := by
  unfold budget rate jet
  rw [level_eq hm]
  ring

theorem dual_majorant {m v L : ℝ} (hm : 1 < m) (hv : v ∈ values L) :
    v ≤ dual m + (m-1)*L := by
  have h := admissible hm
  have hs := support h.epsilon.le h.upper (h.epsilon.trans h.larger) h.larger rfl
    h.right (high_spec hm).2 hv
  rw [← level_eq hm] at hs
  unfold level at hs
  unfold dual
  apply le_of_mul_le_mul_left _ h.epsilon
  linarith

theorem dual_equal {m : ℝ} (hm : 1 < m) :
    IsGreatest (values (budget m)) (dual m + (m-1)*budget m) := by
  have h := admissible hm
  have hz := (high_spec hm).2
  have hh := candidate_max h hz
  rw [candidate_value h hz, ← level_eq hm, level,
    mul_div_cancel_right₀ _ h.epsilon.ne'] at hh
  exact hh

theorem dual_analytic {m : ℝ} (hm : 1 < m) : AnalyticAt ℝ dual m :=
  (K_analytic _).comp_of_eq (parameter_analytic hm) rfl

theorem dual_prime {m : ℝ} (hm : 1 < m) : HasDerivAt dual (-budget m) m := by
  have hh : IsLocalMin (fun z => dual z + (z-1)*budget m) m := by
    filter_upwards [lt_mem_nhds hm] with z hz using dual_majorant hz (dual_equal hm).1
  have hd := (dual_analytic hm).differentiableAt.hasDerivAt
  have he := hh.hasDerivAt_eq_zero (hd.add (((hasDerivAt_id' m).sub_const 1).mul_const (budget m)))
  simpa only [show deriv dual m = -budget m by linarith] using hd

theorem parameter_prime {m : ℝ} (hm : 1 < m) :
    HasDerivAt parameter (-(parameter m)^2 * jet m) m := by
  have hd := (parameter_analytic hm).differentiableAt.hasDerivAt
  have he := (admissible hm).epsilon
  have h1 := (hd.mul (dual_prime hm)).unique ((low_deriv he).comp m hd)
  have h2 : dual m = Real.log (lower (parameter m)) - cost (parameter m)/parameter m := rfl
  rw [h2, budget_eq hm] at h1
  have hc := cost_pos he
  field_simp at h1
  convert hd using 1
  apply mul_left_cancel₀ hc.ne'
  linarith

theorem alpha_prime {m : ℝ} (hm : 1 < m) : HasDerivAt alpha (jet m) m := by
  have he := (admissible hm).epsilon
  convert (hasDerivAt_const m (1:ℝ)).div (parameter_prime hm) he.ne' using 1
  · rfl
  field_simp ; ring

theorem level_prime {m : ℝ} (hm : 1 < m) :
    HasDerivAt level (parameter m * (1 - level m * jet m)) m := by
  convert (hasDerivAt_id' m).mul (parameter_prime hm) using 1
  · rfl
  unfold level
  ring

theorem cost_identity (e : ℝ) : cost e = Real.sqrt (4+e^2) - 2 := by
  rw [cost_eq, div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 4+e^2)]

theorem cost_prime (e : ℝ) :
    HasDerivAt cost (e / Real.sqrt (4+e^2)) e := by
  rw [funext cost_identity]
  convert ((((hasDerivAt_id' e).pow 2).const_add 4).sqrt (show 4 + e^2 ≠ 0 by positivity)).sub_const 2 using 1
  norm_num
  ring

def lowCurvature (m : ℝ) := (parameter m)^3 / Real.sqrt (4+(parameter m)^2)

theorem cost_parameter_prime {m : ℝ} (hm : 1 < m) :
    HasDerivAt (fun u => cost (parameter u)) (-lowCurvature m * jet m) m := by
  convert (cost_prime (parameter m)).comp m (parameter_prime hm) using 1
  · rfl
  unfold lowCurvature
  ring

def highCurvature (m : ℝ) := ((alpha m - 1)*high m - (1 + alpha m)) /
  (high m * (1+high m)^3)

theorem stationary {m : ℝ} (hm : 1 < m) :
    m = high m/(1+high m) + alpha m * high m/(1+high m)^2 := by
  have hx := (admissible hm).upper
  have h0 : 0 < m := by linarith
  have h1 := sub_pos.mpr hm
  unfold alpha parameter eps
  field_simp
  ring

theorem highCurvature_pos {m : ℝ} (hm : 1 < m) : 0 < highCurvature m := by
  have h := admissible hm
  have hx := h.upper
  have he := h.epsilon
  have hh := h.right
  rw [← level_eq hm,level] at hh
  have hbig : m < (m-1)*high m*high m := by
    apply lt_of_mul_lt_mul_right _ he.le
    linarith
  have h1 : 0 < m := by linarith
  have h2 := sub_pos.mpr hm
  unfold highCurvature
  apply div_pos _ (by positivity)
  unfold alpha parameter eps
  field_simp
  nlinarith [mul_lt_mul_of_pos_left hbig hx]

theorem high_prime {m : ℝ} (hm : 1 < m) :
    HasDerivAt high ((jet m/(1+high m)^2 - 1/high m)/highCurvature m) m := by
  have hx := (admissible hm).upper
  have hd := (high_analytic hm).differentiableAt.hasDerivAt
  have hp : 1+high m ≠ 0 := by positivity
  have hh := (hd.div (hd.const_add 1) hp).add (((alpha_prime hm).mul hd).div
    ((hd.const_add 1).pow 2) (pow_ne_zero 2 hp))
  have hs : (fun z => z) =ᶠ[𝓝 m] (fun z => high z/(1+high z) + alpha z * high z/(1+high z)^2) := by
    filter_upwards [lt_mem_nhds hm] with z hz using stationary hz
  have hi := (hasDerivAt_id' m).unique (hh.congr_of_eventuallyEq hs)
  norm_num [Pi.mul_apply, Pi.pow_apply] at hi
  field_simp at hi
  convert hd using 1
  rw [div_eq_iff (highCurvature_pos hm).ne']
  unfold highCurvature
  field_simp
  linarith

theorem low_formula {m : ℝ} :
    let y := lower (parameter m) - 1
    lowCurvature m = y^3 * (2+y)^3 / ((1+y)^2 * (2+2*y+y^2)) := by
  let e := parameter m
  have hl := lower_pos e
  have he : (lower e - e)*lower e = 1 := by
    rw [show lower e - e = lower (-e) by unfold lower; rw [neg_sq]; ring, lower_mul]
  have heq : e = (lower e ^ 2 - 1) / lower e := by rw [eq_div_iff hl.ne']; linarith
  have hs : Real.sqrt (4+e^2) = (lower e ^ 2 + 1) / lower e := by
    have h : Real.sqrt (4+e^2) = 2*lower e-e := by unfold lower; ring
    rw [h, eq_div_iff hl.ne']
    linarith
  change e^3 / Real.sqrt (4+e^2) = (lower e-1)^3*(2+(lower e-1))^3 /
    ((1+(lower e-1))^2*(2+2*(lower e-1)+(lower e-1)^2))
  rw [hs, show 1+(lower e-1) = lower e by ring,
    show 2+2*(lower e-1)+(lower e-1)^2 = lower e^2+1 by ring]
  conv_lhs => lhs; rw [heq]
  field_simp
  ring

def curvature (m : ℝ) :=
  (1-weight m) * lowCurvature m * jet m ^ 2 +
    weight m/m * (level m * jet m - 1)^2 +
    weight m/highCurvature m * (jet m/(1+high m)^2 - 1/high m)^2

theorem curvature_pos {m : ℝ} (hm : 1 < m) : 0 < curvature m := by
  have h := admissible hm
  have hc := cost_pos h.epsilon
  have hh := h.mass
  have hw : 0 < weight m := by unfold weight; positivity
  have hw1 : weight m < 1 := (div_lt_one (add_pos hc hh)).2 (by linarith)
  have h1 := sub_pos.mpr hw1
  have he := h.epsilon
  have hl : 0 < lowCurvature m := by unfold lowCurvature; positivity
  have hp := highCurvature_pos hm
  have hj := jet_pos hm
  have h0 : 0 < m := by linarith
  unfold curvature
  positivity

theorem budget_identity {c h C H L D : ℝ} (hd : c+h ≠ 0) :
    (C*(c+h) - c*(C+H))/(c+h)^2 * L + c/(c+h)*D =
      (1-c/(c+h))*C*(L/(c+h)) + c/(c+h)*(D - H*(L/(c+h))) := by
  field_simp
  ring

theorem rate_squares {m e x t j k q r : ℝ} (hm : 0 < m) (he : 0 < e) (hx : 0 < x)
    (ht : t = m*e) (_hk : 0 < k) (hq : q = (j/(1+x)^2 - 1/x)/k)
    (hr : r = e*(1-t*j)) :
    ((q*t-x*r)/t^2)/(x/t) - ((q*(1+x)-x*q)/(1+x)^2-r)*j =
      -(1/m)*(t*j-1)^2 - (1/k)*(j/(1+x)^2-1/x)^2 := by
  have hp : 0 < t := ht.symm ▸ mul_pos hm he
  have ha : ((q*t-x*r)/t^2)/(x/t) = q/x-r/t := by field_simp
  have hb : (q*(1+x)-x*q)/(1+x)^2 = q/(1+x)^2 := by ring
  have hc : r/t = (1/m)*(1-t*j) := by rw [hr,ht]; field_simp
  rw [ha,hb,hc,hr,hq]
  have hh : e = t/m := by rw [ht]; field_simp
  rw [hh]
  ring

theorem budget_prime {m : ℝ} (hm : 1 < m) :
    HasDerivAt budget (-curvature m) m := by
  have hi := admissible hm
  have hx := hi.upper
  have ht := level_pos hm
  have hp : 1+high m ≠ 0 := by positivity
  have hd := high_prime hm
  have hr := level_prime hm
  have hc := cost_parameter_prime hm
  have he := (hd.div (hd.const_add 1) hp).sub hr
  have hden := (add_pos (cost_pos hi.epsilon) hi.mass).ne'
  rw [show excess (parameter m) (high m) = high m/(1+high m) - level m by
    rw [level_eq hm]; rfl] at hden
  have hh := (hc.div (hc.add he) hden).mul ((hd.div hr ht.ne').log (div_pos hx ht).ne')
  have hu : budget =ᶠ[𝓝 m] (fun z => cost (parameter z) /
      (cost (parameter z) + (high z/(1+high z)-level z)) * Real.log (high z / level z)) := by
    filter_upwards [lt_mem_nhds hm] with z hz
    unfold budget rate excess
    rw [level_eq hz]
  apply HasDerivAt.congr_of_eventuallyEq _ hu
  convert hh using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  rw [budget_identity hden]
  have hj : Real.log (high m/level m)/(cost (parameter m)+(high m/(1+high m)-level m)) =
      jet m := by unfold jet excess; rw [level_eq hm]
  have hw : cost (parameter m)/(cost (parameter m)+(high m/(1+high m)-level m)) =
      weight m := by unfold weight excess; rw [level_eq hm]
  rw [hj, hw, rate_squares (j := jet m) (show 0 < m by linarith) hi.epsilon hx
    (show level m = m*parameter m from rfl) (highCurvature_pos hm) rfl rfl]
  unfold curvature
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Optimum -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def mu (L : ℝ) := if h : 0 < L then (budget_surj h).choose else 0

theorem mu_spec {L : ℝ} (hL : 0 < L) : 1 < mu L ∧ budget (mu L) = L := by
  simpa [mu,hL] using (budget_surj hL).choose_spec

theorem budget_anti : StrictAntiOn budget (Set.Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ hm => (budget_analytic hm).continuousAt.continuousWithinAt
  · intro m hm
    have h : 1 < m := interior_subset hm
    rw [(budget_prime h).deriv]
    exact neg_neg_of_pos (curvature_pos h)

theorem mu_analytic {L : ℝ} (hL : 0 < L) : AnalyticAt ℝ mu L := by
  obtain ⟨hm,hb⟩ := mu_spec hL
  let H (l m : ℝ) := budget m - l
  have hH : AnalyticAt ℝ (fun p : ℝ × ℝ => H p.1 p.2) (L,mu L) :=
    ((budget_analytic hm).comp_of_eq analyticAt_snd rfl).sub analyticAt_fst
  have hd : HasDerivAt (H L) (-curvature (mu L)) (mu L) := (budget_prime hm).sub_const L
  obtain ⟨f,hf,hf0,hz,_⟩ := branch (H := H) hH (sub_eq_zero.mpr hb) hd
    (neg_ne_zero.mpr (curvature_pos hm).ne')
  apply hf.congr
  filter_upwards [lt_mem_nhds hL,hz,hf.continuousAt.eventually
    (lt_mem_nhds (show 1 < f L by rwa [hf0]))] with l hl hh ha
  exact budget_anti.injOn ha (mu_spec hl).1
    ((sub_eq_zero.mp hh).trans (mu_spec hl).2.symm)

theorem mu_prime {L : ℝ} (hL : 0 < L) :
    HasDerivAt mu (-1 / curvature (mu L)) L := by
  have hm := (mu_spec hL).1
  have hd := (mu_analytic hL).differentiableAt.hasDerivAt
  have hu : (fun l => l) =ᶠ[𝓝 L] budget ∘ mu := by
    filter_upwards [lt_mem_nhds hL] with l hl using (mu_spec hl).2.symm
  have hh := (hasDerivAt_id' L).unique (((budget_prime hm).comp L hd).congr_of_eventuallyEq hu)
  convert hd using 1
  rw [div_eq_iff (curvature_pos hm).ne']
  linarith

def optimum (L : ℝ) := sSup (values L)

theorem optimum_eq {L : ℝ} (hL : 0 < L) :
    optimum L = dual (mu L) + (mu L - 1)*L := by
  obtain ⟨hm,hb⟩ := mu_spec hL
  have hh := dual_equal hm
  rw [hb] at hh
  exact hh.csSup_eq

theorem optimum_analytic {L : ℝ} (hL : 0 < L) : AnalyticAt ℝ optimum L := by
  have hm := (mu_spec hL).1
  have hh := mu_analytic hL
  apply (((dual_analytic hm).comp_of_eq hh rfl).add
    ((hh.sub (analyticAt_const (v := (1:ℝ)))).mul analyticAt_id)).congr
  filter_upwards [lt_mem_nhds hL] with l hl using (optimum_eq hl).symm

theorem optimum_prime {L : ℝ} (hL : 0 < L) : HasDerivAt optimum (mu L - 1) L := by
  obtain ⟨hm,hb⟩ := mu_spec hL
  have hd := mu_prime hL
  have hh := ((dual_prime hm).comp L hd).add ((hd.sub_const 1).mul (hasDerivAt_id' L))
  have he : optimum =ᶠ[𝓝 L] (fun l => dual (mu l) + (mu l - 1)*l) := by
    filter_upwards [lt_mem_nhds hL] with l hl using optimum_eq hl
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hh using 1
  · rfl
  rw [hb]
  ring

theorem optimum_second {L : ℝ} (hL : 0 < L) :
    HasDerivAt (deriv optimum) (-1 / curvature (mu L)) L := by
  apply ((mu_prime hL).sub_const 1).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hL] with l hl using (optimum_prime hl).deriv

def scale := 2 * Real.log 2
def price (r : ℝ) := optimum (scale * r) / scale

theorem scale_pos : 0 < scale := by
  unfold scale
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

theorem price_analytic {r : ℝ} (hr : 0 < r) : AnalyticAt ℝ price r :=
  ((optimum_analytic (mul_pos scale_pos hr)).comp_of_eq
    ((analyticAt_const (v := scale)).mul analyticAt_id) rfl).div_const

theorem price_prime {r : ℝ} (hr : 0 < r) :
    HasDerivAt price (mu (scale*r) - 1) r := by
  have hd := ((optimum_prime (mul_pos scale_pos hr)).comp r
    ((hasDerivAt_id' r).const_mul scale)).div_const scale
  convert hd using 1
  · rfl
  field_simp [scale_pos.ne']

theorem price_second {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv price) (-scale / curvature (mu (scale*r))) r := by
  have hd := ((mu_prime (mul_pos scale_pos hr)).comp r
    ((hasDerivAt_id' r).const_mul scale)).sub_const 1
  have hh : deriv price =ᶠ[𝓝 r] (fun s => mu (scale*s) - 1) := by
    filter_upwards [lt_mem_nhds hr] with s hs using (price_prime hs).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  convert hd using 1
  · rfl
  ring

theorem price_concave : StrictConcaveOn ℝ (Set.Ioi 0) price := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi _)
  · exact fun _ hr => (price_analytic hr).continuousAt.continuousWithinAt
  · intro r hr
    change deriv (deriv price) r < 0
    rw [(price_second hr).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos scale_pos)
      (curvature_pos (mu_spec (mul_pos scale_pos hr)).1)

theorem price_increasing : StrictMonoOn price (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun _ hr => (price_analytic hr).continuousAt.continuousWithinAt
  · intro r hr
    have hh : 0 < r := interior_subset hr
    rw [(price_prime hh).deriv]
    exact sub_pos.mpr (mu_spec (mul_pos scale_pos hh)).1

theorem price_odd :
    ∃ A : ℝ → ℝ, AnalyticAt ℝ A 0 ∧
      ∀ᶠ s in 𝓝 (0:ℝ), A (-s) = -A s ∧ (0 < s → A s = price (s^2) + s^2/2) := by
  obtain ⟨B,hB,h⟩ := variational_odd
  let g (s : ℝ) := Real.sqrt scale * s
  have hg : AnalyticAt ℝ g 0 := analyticAt_const.mul analyticAt_id
  have hg0 : g 0 = 0 := by simp [g]
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa [hg0] using hg.continuousAt.tendsto
  refine ⟨fun s => B (g s)/scale, (hB.comp_of_eq hg hg0).div_const, ?_⟩
  filter_upwards [ht.eventually h] with s hs
  refine ⟨?_, fun hp => ?_⟩
  · rw [show g (-s) = -g s by unfold g; ring, hs.1, neg_div]
  have hh := (hs.2 (mul_pos (Real.sqrt_pos.2 scale_pos) hp)).1.csSup_eq
  rw [show (g s)^2 = scale*s^2 by unfold g; rw [mul_pow, Real.sq_sqrt scale_pos.le]] at hh
  unfold price optimum
  rw [hh]
  field_simp [scale_pos.ne']
  ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Ceiling -/

/-! ## Ceiling -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def phi (y : ℝ) := Real.log (1 + 1/(y*(2+y))) - (1-y)/(y*(2+y))

theorem phi_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt phi
    ((2-y^2-y^3)/(y^2*(1+y)*(2+y)^2)) y := by
  have hd := hasDerivAt_id' y
  have hh := hd.mul (hd.const_add 2)
  have hp : y*(2+y) ≠ 0 := by positivity
  have h := ((((hasDerivAt_const y (1:ℝ)).div hh hp).const_add 1).log
    (show 1+1/(y*(2+y)) ≠ 0 by positivity)).sub ((hd.const_sub 1).div hh hp)
  convert h using 1
  · rfl
  simp only [Pi.mul_apply,Pi.div_apply]
  rw [show 1+1/(y*(2+y)) = (1+y)^2/(y*(2+y)) by field_simp; ring]
  field_simp
  ring

theorem phi_root : ∃! y : ℝ, y ∈ Set.Ioo 0 1 ∧ phi y = 0 := by
  have ha : phi (1/4) < 0 := by
    unfold phi
    rw [show (1:ℝ)+1/(1/4*(2+1/4)) = (5/3)*(5/3) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 5/3) (by norm_num)]
  have hb : 0 < phi (1/2) := by
    unfold phi
    have hh := Real.lt_log_one_add_of_pos (by norm_num : (0:ℝ) < 1/(1/2*(2+1/2)))
    linarith
  have hc : ContinuousOn phi (Set.Ioi 0) :=
    fun _ h => (phi_deriv h).continuousAt.continuousWithinAt
  have ht : StrictMonoOn phi (Set.Ioo 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hc.mono fun _ h => h.1)
    intro y hy
    obtain ⟨h1,h2⟩ := (show y ∈ Set.Ioo 0 1 from interior_subset hy)
    rw [(phi_deriv h1).deriv]
    apply div_pos _ (by positivity)
    nlinarith [mul_lt_mul_of_pos_left h2 (sq_pos_of_pos h1)]
  have hi : ContinuousOn phi (Set.Icc (1/4) (1/2)) := hc.mono fun z h =>
    (show 0 < z by linarith [h.1])
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/4 ≤ 1/2) hi
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ha.le,hb.le⟩)
  have h : y ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact ⟨y,⟨h,hz⟩,fun z h' => ht.injOn h'.1 h (h'.2.trans hz.symm)⟩

structure Endpoint (e : ℝ) : Prop where
  pos : 0 < e
  small : e < 1
  matchInfinity : e*K e = 1 - e + e*Real.log e

theorem endpoint_of_phi {y : ℝ} (hy : y ∈ Set.Ioo (0:ℝ) 1) (h : phi y = 0) :
    let e := y*(2+y)/(1+y)
    Endpoint e ∧ lower e = 1+y ∧ K e = Real.log (1+y) - y/(2+y) := by
  let e := y*(2+y)/(1+y)
  have hp := hy.1
  have he : 0 < e := by unfold e; positivity
  have hl : lower e = 1+y := by
    have hs : Real.sqrt (4+e^2) = ((1+y)^2+1)/(1+y) := by
      apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
      unfold e
      field_simp
      ring
    unfold lower
    rw [hs]
    unfold e
    field_simp
    ring
  have hk : K e = Real.log (1+y) - y/(2+y) := by
    rw [K_smooth,hl]
    ring_nf
  have hi : e*K e = 1-e+e*Real.log e := by
    have hu : 1 + 1/(y*(2+y)) = (1+y)/e := by unfold e; field_simp; ring
    unfold phi at h
    rw [hu, Real.log_div (by positivity) he.ne'] at h
    rw [hk,show Real.log e = Real.log (1+y) - (1-y)/(y*(2+y)) by linarith]
    unfold e
    field_simp
    ring
  have hs : e < 1 := by
    by_contra! hh
    have h₄ : 1/2 ≤ y := by
      by_contra! hm
      unfold e at hh
      rw [le_div_iff₀ (by positivity)] at hh
      nlinarith
    have h₅ := Real.lt_log_one_add_of_pos (by positivity : 0 < 1/(y*(2+y)))
    unfold phi at h
    rw [sub_eq_zero.mp h] at h₅
    field_simp at h₅
    nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (sq_nonneg y)]
  exact ⟨⟨he,hs,hi⟩,hl,hk⟩

theorem active_diff {e x : ℝ} (h : Endpoint e) (hx : 0 < x) :
    active e e x - e*K e = e * Real.log ((1+x)/x) - 1/(1+x) := by
  unfold active
  rw [h.matchInfinity, Real.log_div hx.ne' h.pos.ne', Real.log_div (by positivity) hx.ne']
  field_simp
  ring

theorem active_cap {e x : ℝ} (h : Endpoint e) (hx : e ≤ x) :
    active e e x ≤ e*K e := by
  have he := h.pos
  have hp := he.trans_le hx
  have hb : active e e e ≤ e*K e := by
    simpa [active, div_self he.ne'] using inactive_bound he.le he.le
  have hh := sub_nonpos.mpr hb
  rw [active_diff h he, sub_nonpos, le_div_iff₀ (by positivity)] at hh
  rw [← sub_nonpos, active_diff h hp, sub_nonpos, le_div_iff₀ (by positivity)]
  let X := (1+x)/x
  let E := (1+e)/e
  have hX : 0 < X := by unfold X; positivity
  have hE : 0 < E := by unfold E; positivity
  have h1 : Real.log X ≤ 1/x := by
    apply (Real.log_le_sub_one_of_pos hX).trans
    unfold X
    field_simp
    linarith
  have h2 := Real.log_le_sub_one_of_pos (div_pos hX hE)
  rw [Real.log_div hX.ne' hE.ne'] at h2
  have h3 : (1+e)*(X/E-1) = (e-x)/x := by unfold X E; field_simp; ring
  have h4 : (1+x)*Real.log X ≤ (1+e)*Real.log E := by
    have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1+e)
    rw [h3] at h5
    have h6 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx)
    rw [show (x-e)*(1/x) = -((e-x)/x) by ring] at h6
    linarith
  change e * Real.log X * (1+x) ≤ 1
  change e * Real.log E * (1+e) ≤ 1 at hh
  linarith [mul_le_mul_of_nonneg_left h4 he.le]

theorem cap {e L : ℝ} (h : Endpoint e) (hL : 0 < L) : optimum L ≤ K e := by
  obtain ⟨m,hm,hb⟩ := budget_surj hL
  let x := high m
  let t := level m
  let d := parameter m
  let w := weight m
  have hi := admissible hm
  have he := h.pos
  have hx : 0 < x := hi.upper
  have ht : 0 < t := level_pos hm
  have hc : 0 < cost d := cost_pos hi.epsilon
  have hh : 0 < excess d x := hi.mass
  have hw : 0 < w := div_pos hc (add_pos hc hh)
  have hw1 : w < 1 := (div_lt_one (add_pos hc hh)).2 (by linarith)
  have hl : 1 < lower d := lower_gt hi.epsilon
  have hp := lower_pos d
  have hlow := inactive_bound he.le (sub_nonneg.mpr hl.le)
  rw [show 1+(lower d-1) = lower d by ring, show (lower d-1)/lower d-(lower d-1) =
    -cost d by unfold cost; field_simp; ring] at hlow
  have hx1 : 1 < x := by
    have hc := cut_pos hm
    have hs : 1 < cut m := by
      by_contra! hu
      nlinarith [cut_eq hm, mul_le_mul_of_nonneg_left (show cut m * cut m ≤ 1 by nlinarith)
        (sub_pos.mpr hm).le]
    exact hs.trans (high_spec hm).1
  have ha := (active_move (e := e) he ht hx).trans (active_cap h (h.small.trans hx1).le)
  have hz : (1-w)*cost d = w*(x/(1+x)-t) := by
    have hi : t = threshold d x := level_eq hm
    rw [hi]
    change (1-cost d/(cost d + excess d x))*cost d = cost d/(cost d+excess d x)*excess d x
    field_simp
    ring
  have heq : optimum L = (1-w)*Real.log (lower d)+w*Real.log (1+x)-w*Real.log (x/t) := by
    have hm' := candidate_max hi (high_spec hm).2
    rw [← hb]
    unfold optimum budget
    rw [hm'.csSup_eq]
    unfold candidate rate
    rw [← level_eq hm]
    rfl
  rw [heq]
  apply le_of_mul_le_mul_left _ he
  change e*Real.log (lower d)+ -cost d ≤ e*K e at hlow
  linarith [mul_le_mul_of_nonneg_left hlow (sub_nonneg.mpr hw1.le),
    mul_le_mul_of_nonneg_left ha hw.le]

theorem cap_approx {e δ : ℝ} (h : Endpoint e) (hd : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ K e - δ < optimum L := by
  have he := h.pos
  have he1 := sub_pos.mpr h.small
  let x := max (1/(1-e)) (1/(e*δ))
  have hx : 0 < x := lt_of_lt_of_le (by positivity : 0 < 1/(1-e)) (le_max_left _ _)
  have h1 := (div_le_iff₀ he1).mp (show 1/(1-e) ≤ x from le_max_left _ _)
  have h2 := (div_le_iff₀ (mul_pos he hd)).mp (show 1/(e*δ) ≤ x from le_max_right _ _)
  have h3 : e < x/(1+x) := (lt_div_iff₀ (by positivity)).2 (by linarith)
  have h4 : 1/(1+x) < e*δ := (div_lt_iff₀ (by positivity)).2 (by linarith [mul_pos he hd])
  have htx := h3.trans (div_lt_self hx (by linarith))
  let j := x/(1+x)-e
  let w := cost e / (cost e + j)
  let L := w * Real.log (x/e)
  let v := (1-w)*Real.log (lower e) + w*Real.log (1+x) - L
  have hc := cost_pos he
  have hj : 0 < j := sub_pos.mpr h3
  have hw : 0 < w := div_pos hc (add_pos hc hj)
  have hw1 : w < 1 := (div_lt_one (add_pos hc hj)).2 (by linarith)
  have hl := lower_gt he
  have hlow : slack e (lower e - 1) = -cost e := by
    unfold slack cost
    rw [min_eq_left (lower_lt he).le, show 1+(lower e-1) = lower e by ring]
    have hp := lower_pos e
    field_simp
    ring
  have hhigh : slack e x = j := by unfold slack; rw [min_eq_right htx.le]
  have hz : (1-w)*cost e = w*j := by unfold w; field_simp; ring
  have hv : v ∈ values L := by
    refine ⟨2,e,(fun i => if i = 0 then 1-w else w),
      (fun i => if i = 0 then lower e-1 else x),he,h.small,?_,?_,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [hw.le,hw1.le]
    · intro i
      fin_cases i <;> simp [hl.le,hx.le]
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two,hlow,hhigh]; linarith
    · simp [Fin.sum_univ_two,atomRate,(lower_lt he).le,not_le.mpr htx,L]
    · simp [Fin.sum_univ_two,v]
  have hL : 0 < L := mul_pos hw (Real.log_pos ((one_lt_div he).2 htx))
  refine ⟨L,hL,lt_of_lt_of_le ?_ (le_csSup ⟨dual 2+(2-1)*L,
    fun _ hu => dual_majorant (by norm_num) hu⟩ hv)⟩
  have ha := active_diff h hx
  have hb := Real.log_nonneg ((one_le_div hx).2 (by linarith : x ≤ 1+x))
  have hs : e*K e = e*Real.log (lower e)-cost e := by unfold K cost; field_simp
  have ht : e*v-e*K e = w*(active e e x-e*K e) := by
    unfold v L active
    unfold j at hz
    linarith [congrArg (fun a => w*a) hs]
  apply lt_of_mul_lt_mul_left _ he.le
  have hh : -e*δ < w*(active e e x-e*K e) := by
    rw [ha]
    linarith [mul_nonneg hw.le (mul_nonneg he.le hb),
      mul_lt_mul_of_pos_right hw1 (by positivity : 0 < 1/(1+x))]
  linarith

theorem price_cap {e : ℝ} (h : Endpoint e) :
    IsLUB (price '' Set.Ioi 0) (K e / scale) ∧ Tendsto price atTop (𝓝 (K e / scale)) := by
  have hupper {r : ℝ} (hr : 0 < r) : price r ≤ K e / scale :=
    div_le_div_of_nonneg_right (cap h (mul_pos scale_pos hr)) scale_pos.le
  have hlow {b : ℝ} (hb : b < K e / scale) : ∃ r : ℝ, 0 < r ∧ b < price r := by
    obtain ⟨L,hL,hv⟩ := cap_approx h (sub_pos.mpr ((lt_div_iff₀ scale_pos).mp hb))
    refine ⟨L/scale,div_pos hL scale_pos,?_⟩
    unfold price
    rw [mul_div_cancel₀ _ scale_pos.ne',lt_div_iff₀ scale_pos]
    linarith
  constructor
  · constructor
    · rintro _ ⟨r,hr,rfl⟩
      exact hupper hr
    · intro b hb
      by_contra! h'
      obtain ⟨r,hr,hh⟩ := hlow h'
      exact hh.not_ge (hb (Set.mem_image_of_mem _ hr))
  · apply tendsto_order.2
    constructor
    · intro b hb
      obtain ⟨r,hr,hh⟩ := hlow hb
      filter_upwards [eventually_gt_atTop r] with z hz
      exact hh.trans (price_increasing hr (hr.trans hz) hz)
    · intro b hb
      filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz using (hupper hz).trans_lt hb

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Hessian -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Limit
variable {y t : ℝ}

def c (y : ℝ) := y^2/(1+y)
def dc (y : ℝ) := y*(2+y)/(1+y)^2
def D (y t : ℝ) := 1-t+c y
def F (y t : ℝ) := ((1-t)*Real.log (1+y)+c y*Real.log t)/D y t
def Fy (y t : ℝ) := ((1-t)/(1+y)+dc y*(Real.log t-F y t))/D y t
def Ft (y t : ℝ) := (F y t-Real.log (1+y)+c y/t)/D y t

theorem c_prime (h : 0 < y) : HasDerivAt c (dc y) y := by
  have a := hasDerivAt_id' y
  convert (a.pow 2).div (a.const_add 1) (show 1+y ≠ 0 by positivity) using 1 <;> try rfl
  unfold dc
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem dc_prime (h : 0 < y) : HasDerivAt dc (2/(1+y)^3) y := by
  have a := hasDerivAt_id' y
  convert (a.mul (a.const_add 2)).div ((a.const_add 1).pow 2)
    (show (1+y)^2 ≠ 0 by positivity) using 1 <;> try rfl
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem gradient (h : 0 < y) (ht : 0 < t) (hu : t < 1) :
    HasDerivAt (fun z => F z t) (Fy y t) y ∧ HasDerivAt (F y) (Ft y t) t := by
  have hd : D y t ≠ 0 := by
    have hc : 0 < c y := by unfold c; positivity
    unfold D; linarith
  have ha := hasDerivAt_id' t
  have hb := ((hasDerivAt_id' y).const_add 1).log (show 1+y ≠ 0 by positivity)
  constructor
  · convert ((hb.const_mul (1-t)).add ((c_prime h).mul_const (Real.log t))).div
      ((c_prime h).const_add (1-t)) hd using 1 <;> try rfl
    unfold Fy F
    change _ = (_ * D y t - ((1-t)*Real.log (1+y)+c y*Real.log t)*dc y)/(D y t)^2
    field_simp
    ring
  · convert (((ha.const_sub 1).mul_const (Real.log (1+y))).add
      ((ha.log ht.ne').const_mul (c y))).div ((ha.const_sub 1).add_const (c y)) hd using 1 <;> try rfl
    unfold Ft F
    change _ = (_ * D y t - ((1-t)*Real.log (1+y)+c y*Real.log t)*(-1))/(D y t)^2
    field_simp
    ring

theorem center (h : y ∈ Set.Ioo (0:ℝ) 1) (hz : phi y = 0) (ht : t = y*(2+y)/(1+y)) :
    0 < t ∧ t < 1 ∧ D y t = (1-y)/(1+y) ∧
    F y t = Real.log (1+y)-y/(2+y) ∧ Real.log t-F y t = -(1-t)/t ∧
    Fy y t = 0 ∧ Ft y t = 0 := by
  obtain ⟨he,_,hk⟩ := endpoint_of_phi h hz
  rw [← ht] at he hk
  have hy := h.1
  have hh := h.2
  have hp := he.pos
  have hd : D y t = (1-y)/(1+y) := by unfold D c; rw [ht]; field_simp; ring
  have hd' : 0 < D y t := by rw [hd]; exact div_pos (by linarith) (by positivity)
  have ha : Real.log (1+y) - K t = c y/t := by rw [hk,ht,c]; field_simp; ring
  have hb : Real.log t-K t = -(1-t)/t := by
    rw [eq_div_iff hp.ne']
    linarith [he.matchInfinity]
  have hf : F y t = K t := by
    rw [F,div_eq_iff hd'.ne',D]
    linear_combination (1-t)*ha + c y*hb
  refine ⟨hp,he.small,hd,hf.trans hk,by rw [hf,hb],?_,?_⟩
  · rw [Fy,hf,hb,dc,ht]
    apply div_eq_zero_iff.mpr
    left
    field_simp
    ring
  · rw [Ft,hf,← ha]
    ring

theorem diagonal (h : y ∈ Set.Ioo (0:ℝ) 1) (hz : phi y = 0) (ht : t = y*(2+y)/(1+y)) :
    HasDerivAt (Fy y) 0 t ∧ HasDerivAt (fun z => Ft z t) 0 y ∧
    HasDerivAt (fun z => Fy z t)
      (-((1-y-y^2)*(y^2+2*y+2))/((1-y)*(1+y)^2*y*(2+y))) y ∧
    HasDerivAt (Ft y) (-(1+y)^2/((1-y)*(2+y)^2)) t := by
  obtain ⟨hp,hu,hd,hf,hl,hY,hT⟩ := center h hz ht
  have hy := h.1
  have hh := sub_pos.mpr h.2
  have hd' : 0 < D y t := by rw [hd]; positivity
  have hny := (div_eq_zero_iff.mp hY).resolve_right hd'.ne'
  have hnt := (div_eq_zero_iff.mp hT).resolve_right hd'.ne'
  obtain ⟨ay,at'⟩ := gradient hy hp hu
  rw [hY] at ay
  rw [hT] at at'
  have ht' := hasDerivAt_id' t
  have hy' := hasDerivAt_id' y
  have dty := (ht'.const_sub 1).add_const (c y)
  have dyy := (c_prime hy).const_add (1-t)
  have h1 : 1+y ≠ 0 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · convert (((ht'.const_sub 1).div_const (1+y)).add
      (((ht'.log hp.ne').sub at').const_mul (dc y))).div dty hd'.ne' using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.sub_apply,hny]
    rw [dc,ht]
    field_simp
    ring
  · convert ((ay.sub ((hy'.const_add 1).log h1)).add ((c_prime hy).div_const t)).div
      dyy hd'.ne' using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.sub_apply,hnt]
    rw [dc,ht]
    field_simp
    ring
  · convert (((hasDerivAt_const y (1-t)).div (hy'.const_add 1) h1).add
      ((dc_prime hy).mul (ay.const_sub (Real.log t)))).div dyy hd'.ne' using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.mul_apply,Pi.div_apply,hny]
    change _ = (_ * D y t - 0 * dc y)/(D y t)^2
    rw [hl,hd,ht]
    field_simp
    ring
  · convert ((at'.sub_const (Real.log (1+y))).add
      ((hasDerivAt_const t (c y)).div ht' hp.ne')).div dty hd'.ne' using 1 <;> try rfl
    simp only [Pi.add_apply,Pi.div_apply,hnt]
    change _ = (_ * D y t - 0 * (-1))/(D y t)^2
    rw [hd,ht,c]
    field_simp
    ring

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization.Limit

/-! ## Boundary -/

/-! ## FixedLaw -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-- Finite law at threshold t with mean rate L, mean slack z and net objective v.
The constraint z = 0 is intentionally imposed only when forming the value. -/
def records (t L z v : ℝ) : Prop := ∃ (n : ℕ) (w y : Fin n → ℝ),
  (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ y i) ∧ (∑ i, w i) = 1 ∧
  (∑ i, w i * slack t (y i)) = z ∧ (∑ i, w i * atomRate t (y i)) = L ∧
  (∑ i, w i * Real.log (1+y i)) - L = v

def fixed (t L : ℝ) := sSup {v | records t L 0 v}

theorem records.mix {t l m v u z b p : ℝ} (h : records t l z v) (g : records t m b u)
    (hp : 0 ≤ p) (hp' : p ≤ 1) :
    records t (p*l+(1-p)*m) (p*z+(1-p)*b) (p*v+(1-p)*u) := by
  obtain ⟨n,w,y,hw,hy,hn,hz,hl,hv⟩ := h
  obtain ⟨k,r,x,hr,hx,hk,hb,hm,hu⟩ := g
  refine ⟨n+k,Fin.addCases (fun i => p*w i) (fun i => (1-p)*r i),
    Fin.addCases y x,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]; exact mul_nonneg hp (hw i)
    · simp only [Fin.addCases_right]; exact mul_nonneg (sub_nonneg.mpr hp') (hr j)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]; exact hy i
    · simp only [Fin.addCases_right]; exact hx j
  · simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,← Finset.mul_sum,hn,hk]
    ring
  · simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,mul_assoc,← Finset.mul_sum,hz,hb]
  · simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,mul_assoc,← Finset.mul_sum,hl,hm]
  · simp only [Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,mul_assoc,← Finset.mul_sum,
      sub_eq_iff_eq_add.mp hv,sub_eq_iff_eq_add.mp hu]
    ring

theorem record_atom {t y : ℝ} (hy : 0 ≤ y) :
    records t (atomRate t y) (slack t y) (Real.log (1+y)-atomRate t y) := by
  refine ⟨1,fun _ => 1,fun _ => y,fun _ => zero_le_one,fun _ => hy,?_,?_,?_,?_⟩ <;> simp

theorem active_gain {t y : ℝ} (ht : 0 < t) (hy : t < y) :
    Real.log (1+y) - atomRate t y = Real.log (t*(1+y)/y) := by
  have hp := ht.trans hy
  unfold atomRate
  rw [ite_eq_right hy.not_ge,Real.log_div hp.ne' ht.ne',Real.log_div (by positivity) hp.ne',
    Real.log_mul ht.ne' (by positivity)]
  ring

theorem records.affine {t L z v B C : ℝ} (h : records t L z v)
    (hb : ∀ y : ℝ, 0 ≤ y → Real.log (1+y) - atomRate t y + B*slack t y ≤ C) :
    v+B*z ≤ C := by
  obtain ⟨n,w,y,hw,hy,hn,hz,hl,hv⟩ := h
  have hi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hb (y i) (hy i)) (hw i))
  simp only [mul_add,mul_sub,show ∀ i, w i * (B*slack t (y i)) =
    B*(w i*slack t (y i)) from fun i => by ring, Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.sum_mul,hn,one_mul,hz,hl,hv] at hi
  exact hi

theorem records.upper {t L z v : ℝ} (ht : 0 < t) (h : records t L z v) : v ≤ Real.log (1+t) := by
  have hb (y : ℝ) (hy : 0 ≤ y) : Real.log (1+y)-atomRate t y + 0*slack t y ≤ Real.log (1+t) := by
    rw [zero_mul,add_zero]
    rcases le_or_gt y t with hh|hh
    · simp only [atomRate,ite_eq_left hh,sub_zero]
      exact Real.log_le_log (by positivity) (by linarith)
    · rw [active_gain ht hh]
      have hp := ht.trans hh
      exact Real.log_le_log (by positivity) ((div_le_iff₀ hp).2 (by linarith))
  simpa using h.affine hb

theorem fixed_upper {t L : ℝ} (ht : 0 < t) (hne : ∃ v, records t L 0 v) :
    fixed t L ≤ Real.log (1+t) :=
  csSup_le hne (fun _ h => records.upper ht h)

theorem records.le_fixed {t L v : ℝ} (ht : 0 < t) (h : records t L 0 v) :
    v ≤ fixed t L := le_csSup ⟨Real.log (1+t),fun _ hv => records.upper ht hv⟩ h

theorem record_signs {t L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hL : 0 < L) :
    ∃ z v b u, records t L z v ∧ records t L b u ∧ 0 < z ∧ b < 0 := by
  let c := t^2/(1+t)
  have hc : 0 < c := by unfold c; positivity
  let R := max (L*(1+c)/c) (Real.log (1/(1-t))) + 1
  have h1 : L*(1+c)/c < R := lt_of_le_of_lt (le_max_left _ _) (by unfold R; exact lt_add_one _)
  have h2 : Real.log (1/(1-t)) < R := lt_of_le_of_lt (le_max_right _ _) (by unfold R; exact lt_add_one _)
  have h3 := (div_lt_iff₀ hc).mp h1
  have h4 : L < R := by nlinarith only [h3,hL,hc]
  have hR := hL.trans h4
  let y := t*Real.exp R
  have hy : t < y := lt_mul_of_one_lt_right ht (Real.one_lt_exp_iff.mpr hR)
  have hp := ht.trans hy
  have ht' := sub_pos.mpr ht1
  have h5 := (div_lt_iff₀ ht').mp ((Real.log_lt_iff_lt_exp (by positivity)).mp h2)
  have h6 : 0 < slack t y := by
    unfold slack
    rw [min_eq_right hy.le,sub_pos,lt_div_iff₀ (by positivity)]
    unfold y
    linarith only [mul_lt_mul_of_pos_left h5 ht]
  have h7 : slack t y < 1 := by
    unfold slack
    rw [min_eq_right hy.le]
    exact (sub_lt_self _ ht).trans ((div_lt_one (by positivity)).2 (by linarith only))
  have h8 : atomRate t y = R := by
    simp only [atomRate,ite_eq_right hy.not_ge,y,mul_div_cancel_left₀ _ ht.ne',Real.log_exp]
  let p := L/R
  have h9 : 0 < p := div_pos hL hR
  have h10 : p < 1 := (div_lt_one hR).2 h4
  have h0 := (record_atom (t := t) hp.le).mix (record_atom (le_refl (0:ℝ))) h9.le h10.le
  have hh := (record_atom (t := t) hp.le).mix (record_atom ht.le) h9.le h10.le
  have hi : p*R = L := div_mul_cancel₀ _ hR.ne'
  have hj : slack t t = -c := by unfold slack c; rw [min_self]; field_simp; ring
  simp only [h8,hi,show atomRate t t = 0 by simp [atomRate], hj,mul_zero,add_zero] at hh
  simp only [h8,hi,show atomRate t 0 = 0 by simp [atomRate,ht.le],
    show slack t 0 = 0 by simp [slack,min_eq_left ht.le],mul_zero,add_zero] at h0
  refine ⟨_,_,_,_,h0,hh,mul_pos h9 h6,?_⟩
  have h11 : p*(1+c) < c := by unfold p; rw [div_mul_eq_mul_div,div_lt_iff₀ hR]; linarith only [h3]
  linarith only [h11,mul_lt_mul_of_pos_left h7 h9]

theorem record_mix_zero {t L z v b u : ℝ} (h : records t L z v) (g : records t L b u)
    (hz : 0 ≤ z) (hb : b < 0) :
    records t L 0 ((-b*v+z*u)/(z-b)) := by
  have hd : 0 < z-b := by linarith
  have hh := h.mix g (div_nonneg (neg_nonneg.mpr hb.le) hd.le)
    ((div_le_one hd).2 (by linarith))
  rw [show -b/(z-b)*L + (1 - -b/(z-b))*L = L by ring,
      show -b/(z-b)*z + (1 - -b/(z-b))*b = 0 by field_simp; ring,
      show -b/(z-b)*v + (1 - -b/(z-b))*u = (-b*v+z*u)/(z-b) by field_simp; ring] at hh
  exact hh

theorem fixed_nonempty {t L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hL : 0 < L) :
    ∃ v, records t L 0 v := by
  obtain ⟨_,_,_,_,h,g,hz,hb⟩ := record_signs ht ht1 hL
  exact ⟨_,record_mix_zero h g hz.le hb⟩

theorem slack_penalty {t L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ z v, records t L z v → v ≤ fixed t L + C*|z| := by
  obtain ⟨a,r,b,u,h,g,ha,hb⟩ := record_signs ht ht1 hL
  let C := max (max ((fixed t L - u)/(-b)) ((fixed t L - r)/a)) 1
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  intro z v hv
  rcases le_or_gt 0 z with hz|hz
  · have hh := (record_mix_zero hv g hz hb).le_fixed ht
    have hi := (div_le_iff₀ (by linarith : 0 < z-b)).mp hh
    have hj := (div_le_iff₀ (neg_pos.mpr hb)).mp
      (show (fixed t L-u)/(-b) ≤ C from (le_max_left _ _).trans (le_max_left _ _))
    rw [abs_of_nonneg hz]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hb)
    linarith [mul_le_mul_of_nonneg_left hj hz]
  · have hh := (record_mix_zero h hv ha.le hz).le_fixed ht
    have hi := (div_le_iff₀ (by linarith : 0 < a-z)).mp hh
    have hj := (div_le_iff₀ ha).mp
      (show (fixed t L-r)/a ≤ C from (le_max_right _ _).trans (le_max_left _ _))
    rw [abs_of_neg hz]
    apply le_of_mul_le_mul_left _ ha
    linarith [mul_le_mul_of_nonpos_left hj hz.le]

theorem fixed_nonneg {t L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hL : 0 < L) :
    0 ≤ fixed t L := by
  obtain ⟨C,hc,hh⟩ := slack_penalty ht ht1 hL
  by_contra! hu
  let R := max L (L*(C-Real.log t)/(-fixed t L)) + 1
  have h1 : L < R := lt_of_le_of_lt (le_max_left _ _) (by unfold R; exact lt_add_one _)
  have h2 : L*(C-Real.log t)/(-fixed t L) < R :=
    lt_of_le_of_lt (le_max_right _ _) (by unfold R; exact lt_add_one _)
  have hR := hL.trans h1
  let y := t*Real.exp R
  have hy : t < y := lt_mul_of_one_lt_right ht (Real.one_lt_exp_iff.mpr hR)
  have hp := ht.trans hy
  have h3 : atomRate t y = R := by
    simp only [atomRate,ite_eq_right hy.not_ge,y,mul_div_cancel_left₀ _ ht.ne',Real.log_exp]
  let p := L/R
  have h4 : 0 < p := div_pos hL hR
  have h5 : p < 1 := (div_lt_one hR).2 h1
  have h0 := (record_atom (t := t) hp.le).mix (record_atom (le_refl (0:ℝ))) h4.le h5.le
  have hi : p*R = L := div_mul_cancel₀ _ hR.ne'
  simp only [h3,hi,show atomRate t 0 = 0 by simp [atomRate,ht.le],
    show slack t 0 = 0 by simp [slack,min_eq_left ht.le],mul_zero,add_zero,add_zero,
    Real.log_one,sub_zero] at h0
  have hb := hh _ _ h0
  have hs : |slack t y| ≤ 1 := by
    unfold slack
    rw [min_eq_right hy.le,abs_le]
    have h6 : y/(1+y) < 1 := (div_lt_one (by positivity)).2 (by linarith only)
    have h7 : 0 < y/(1+y) := by positivity
    constructor <;> linarith only [h7,h6,ht1,ht]
  have hg : Real.log t ≤ Real.log (1+y)-R := by
    rw [← h3,active_gain ht hy]
    exact Real.log_le_log ht ((le_div_iff₀ hp).2 (by linarith only [ht]))
  have hj : p*(C-Real.log t) < -fixed t L := by
    unfold p
    rw [div_mul_eq_mul_div,div_lt_iff₀ hR]
    linarith only [(div_lt_iff₀ (neg_pos.mpr hu)).mp h2]
  rw [abs_mul,abs_of_pos h4] at hb
  linarith only [hb,hj,mul_le_mul_of_nonneg_left hs (mul_pos hc h4).le, mul_le_mul_of_nonneg_left hg h4.le]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Boundary -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

theorem move_atom {s t y : ℝ} (hs : 0 < s) (ht : 0 < t) (hy : 0 ≤ y) :
    let z := t*y/s
    atomRate t z = atomRate s y ∧
    Real.log (1+y) ≤ Real.log (1+z) + |s-t|/t ∧
    |slack t z - slack s y| ≤ |s-t|/t + |s-t| := by
  let z := t*y/s
  have hz : 0 ≤ z := by unfold z; positivity
  have h1 : z ≤ t ↔ y ≤ s := by
    unfold z
    rw [div_le_iff₀ hs,mul_le_mul_iff_right₀ ht]
  have h2 : y-z = (s-t)*z/t := by unfold z; field_simp
  have hp : |y-z| ≤ |s-t|/t * z := by
    rw [h2,abs_div,abs_mul,abs_of_nonneg hz,abs_of_pos ht]
    exact le_of_eq (by ring)
  refine ⟨?_,?_,?_⟩
  · change atomRate t z = atomRate s y
    unfold atomRate
    simp only [h1,show z/t = y/s by unfold z;field_simp]
  · have hi := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1+y by positivity)
      (show 0 < 1+z by positivity))
    rw [Real.log_div (by positivity) (by positivity)] at hi
    have hh : (1+y)/(1+z) ≤ |s-t|/t+1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [le_abs_self (y-z),show 0 ≤ |s-t|/t by positivity]
    change Real.log (1+y) ≤ Real.log (1+z) + |s-t|/t
    linarith
  · have h3 : |z/(1+z)-y/(1+y)| ≤ |s-t|/t := by
      rw [show z/(1+z)-y/(1+y) = -(y-z)/((1+z)*(1+y)) by field_simp; ring,
        abs_div,abs_neg,abs_of_pos (by positivity : 0 < (1+z)*(1+y)),div_le_iff₀ (by positivity)]
      exact hp.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h4 : |min z t - min y s| ≤ |s-t| := by
      by_cases h : y ≤ s
      · rw [min_eq_left h,min_eq_left (h1.mpr h),abs_sub_comm,h2,abs_div,abs_mul,
          abs_of_nonneg hz,abs_of_pos ht,div_le_iff₀ ht]
        exact mul_le_mul_of_nonneg_left (h1.mpr h) (abs_nonneg _)
      · rw [min_eq_right (le_of_not_ge h),min_eq_right (le_of_not_ge (mt h1.mp h)),abs_sub_comm]
    change |slack t z - slack s y| ≤ _
    unfold slack
    rw [show z/(1+z)-min z t-(y/(1+y)-min y s) = z/(1+z)-y/(1+y)-(min z t-min y s) by ring]
    exact (abs_sub _ _).trans (add_le_add h3 h4)

theorem fixed_upperSemicontinuous {t L : ℝ} (ht : 0 < t) (ht1 : t < 1) (hL : 0 < L) :
    UpperSemicontinuousAt (fun s => fixed s L) t := by
  obtain ⟨C,hc,hpen⟩ := slack_penalty ht ht1 hL
  let F (s : ℝ) := fixed t L + C * (|s-t|/t + |s-t|) + |s-t|/t
  have hF : ContinuousAt F t := by unfold F; fun_prop
  intro q hq
  have hh : F t < q := by simpa [F] using hq
  filter_upwards [lt_mem_nhds ht,gt_mem_nhds ht1,hF.eventually (gt_mem_nhds hh)] with s hs hs1 hsq
  apply lt_of_le_of_lt _ hsq
  apply csSup_le (s := {v | records s L 0 v}) (fixed_nonempty hs hs1 hL)
  rintro v ⟨n,w,y,hw,hy,hn,hz,hr,hv⟩
  let z (i : Fin n) := t*y i/s
  have h (i : Fin n) := move_atom hs ht (hy i)
  have hrec : records t L (∑ i, w i * slack t (z i)) ((∑ i, w i * Real.log (1+z i))-L) := by
    refine ⟨n,w,z,hw,fun i => div_nonneg (mul_nonneg ht.le (hy i)) hs.le,hn,rfl,?_,rfl⟩
    exact (Finset.sum_congr rfl fun i _ => congrArg (w i * ·) (h i).1).trans hr
  have hδ : |∑ i, w i * slack t (z i)| ≤ |s-t|/t + |s-t| := by
    rw [← sub_zero (∑ i, w i * slack t (z i)),← hz,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh' := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (h i).2.2 (hw i))
    rw [← Finset.sum_mul,hn,one_mul] at hh'
    simp only [← mul_sub,abs_mul,abs_of_nonneg (hw _)]
    exact hh'
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (h i).2.1 (hw i))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hn,one_mul] at hb
  change (∑ i, w i * Real.log (1+y i)) ≤ (∑ i, w i * Real.log (1+z i))+ |s-t|/t at hb
  unfold F
  linarith only [hpen _ _ hrec, mul_le_mul_of_nonneg_left hδ hc.le,hb,hv]

theorem fixed_zero {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s => fixed s L) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs hs1 using
      hb.trans_le (fixed_nonneg hs hs1 hL)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1)),mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hb)] with s hs hs1 hs2
    have h : 0 < s := hs
    exact (fixed_upper h (fixed_nonempty h hs1 hL)).trans_lt
      ((Real.log_le_sub_one_of_pos (by positivity)).trans_lt (by linarith))

theorem bound_one {s B y : ℝ} (hs : 1/2 < s) (hs1 : s < 1) (hb : 3 ≤ B) (hy : 0 ≤ y) :
    Real.log (1+y) - atomRate s y + B * slack s y ≤ 1/B + B*(1-s) := by
  have hp : 0 < B := by linarith
  have h0 : 0 < s := by linarith
  have hh := mul_pos hp (sub_pos.mpr hs1)
  have hi : 0 < 1/B := by positivity
  rcases le_or_gt y s with h|h
  · simp only [atomRate,ite_eq_left h,sub_zero,slack,min_eq_left h]
    have h1 : Real.log (1+y) ≤ y := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+y)]
    have h2 : y/(1+y)-y ≤ -y^2/2 := by
      rw [show y/(1+y)-y = -(y^2/(1+y)) by field_simp;ring,neg_div,neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have h3 : y+B*(-y^2/2) ≤ 1/B := by
      rw [le_div_iff₀ hp]
      nlinarith [sq_nonneg (1-B*y)]
    linarith [mul_le_mul_of_nonneg_left h2 hp.le]
  · rw [active_gain h0 h]
    have hpy := h0.trans h
    let z := y/(1+y)
    have hz : 1/3 < z := by unfold z; rw [lt_div_iff₀ (by positivity)];linarith
    have hz1 : z < 1 := (div_lt_one (by positivity)).2 (by linarith)
    rw [show slack s y = z-s by unfold slack;rw [min_eq_right h.le],
        show s*(1+y)/y = s/z by unfold z; field_simp]
    rcases le_or_gt s z with hd|hd
    · have hl := Real.log_nonpos (show 0 ≤ s/z from div_nonneg h0.le (by linarith))
        ((div_le_one (by linarith)).2 hd)
      linarith [mul_le_mul_of_nonneg_left hz1.le hp.le]
    · have hl := Real.log_le_sub_one_of_pos (div_pos h0 (by linarith : 0 < z))
      have ha : s/z - 1 ≤ B*(s-z) := by
        rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
        have h2 : 1 ≤ B*z := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h2 (sub_pos.mpr hd).le]
      linarith

theorem fixed_one {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s => fixed s L) (𝓝[<] 1) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with s hs hs1 using
      hb.trans_le (fixed_nonneg hs1 hs hL)
  · intro b hb
    let B := 3+2/b
    have hB : 3 ≤ B := by unfold B; linarith [show 0 < 2/b by positivity]
    have hp : 0 < B := by linarith
    have hh : 1/B < b := by
      rw [div_lt_iff₀ hp]
      unfold B
      field_simp
      linarith
    have hc : ContinuousAt (fun s => 1/B+B*(1-s)) (1:ℝ) := by fun_prop
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),mem_nhdsWithin_of_mem_nhds
      (hc.eventually (gt_mem_nhds (show 1/B+B*(1-1) < b by simpa using hh)))] with s hs hs1 hq
    have h0 : 0 < s := by linarith
    have h1 : s < 1 := hs
    refine lt_of_le_of_lt (csSup_le (s := {v | records s L 0 v})
      (fixed_nonempty h0 h1 hL) ?_) hq
    intro v hv
    simpa using records.affine hv (fun y hy => bound_one hs1 h1 hB hy)

theorem fixed_attains {L : ℝ} (hL : 0 < L) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, fixed t L = optimum L ∧
      ∀ s ∈ Set.Ioo (0:ℝ) 1, fixed s L ≤ fixed t L := by
  have hb (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) : fixed s L ≤ optimum L := by
    apply csSup_le (s := {v | records s L 0 v}) (fixed_nonempty hs.1 hs.2 hL)
    rintro v ⟨n,w,y,hw,hy,hn,hz,hr,hv⟩
    exact le_csSup ⟨dual 2+(2-1)*L,fun _ hu => dual_majorant (by norm_num) hu⟩
      (show v ∈ values L from ⟨n,s,w,y,hs.1,hs.2,hw,hy,hn,hz,hr,hv⟩)
  obtain ⟨_,_,_,_,_,hm⟩ := all_rates hL
  have hh := hm.1
  rw [← show optimum L = _ from hm.csSup_eq] at hh
  obtain ⟨n,s,w,y,hs,hs1,hw,hy,hn,hz,hr,hv⟩ := hh
  have he := le_antisymm (hb s ⟨hs,hs1⟩) (records.le_fixed hs ⟨n,w,y,hw,hy,hn,hz,hr,hv⟩)
  exact ⟨s,⟨hs,hs1⟩,he,fun t ht => (hb t ht).trans_eq he.symm⟩

/-- Appendix A.3 for the finite-support LP, with upper semicontinuity on the
entire open interval. Here fixed t L is already normalized by subtracting L. -/
theorem boundary_behavior {L : ℝ} (hL : 0 < L) :
    Tendsto (fun s => fixed s L) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun s => fixed s L) (𝓝[<] 1) (𝓝 0) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, UpperSemicontinuousAt (fun s => fixed s L) t) ∧
    (∃ t ∈ Set.Ioo (0:ℝ) 1, fixed t L = optimum L ∧
      ∀ s ∈ Set.Ioo (0:ℝ) 1, fixed s L ≤ fixed t L) :=
  ⟨fixed_zero hL,fixed_one hL,fun _ ht => fixed_upperSemicontinuous ht.1 ht.2 hL,
    fixed_attains hL⟩

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization
