module
public import InfoTheory.PaperProofs.MetricUniversalVectorQuantizationSupport.Optimum
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section
noncomputable section

/-! ## Uniqueness -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

theorem inactive_strict {y e : ℝ} (he : 0 < e) (hy : 0 ≤ y) (hne : y ≠ lower e-1) :
    e*Real.log (1+y)+(y/(1+y)-y) < e*K e := by
  have hl := lower_pos e
  have h : (lower e-e)*lower e = 1 := by
    rw [show lower e - e = lower (-e) by unfold lower; rw [neg_sq]; ring, lower_mul]
  have ha := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1+y by positivity) hl)
  rw [Real.log_div (by positivity) hl.ne'] at ha
  have hc : e*K e = e*Real.log (lower e) - (lower e-1)^2 / lower e := by
    unfold K
    field_simp
  have hb : e*((1+y)/lower e-1)+(y/(1+y)-y)+(lower e-1)^2/lower e =
      -(1+y-lower e)^2/((1+y)*lower e^2) := by
    field_simp
    linear_combination -(1+y)*(1+y-lower e)*h
  have hn : 1+y-lower e ≠ 0 := by intro h'; apply hne; linarith
  have ht : -(1+y-lower e)^2/((1+y)*lower e^2) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hn)) (by positivity)
  linarith [mul_le_mul_of_nonneg_left ha he.le]

theorem active_move_strict {t s y e : ℝ} (ht : 0 < t) (hs : 0 < s) (hy : 0 < y)
    (hne : s ≠ t) :
    e*Real.log (1+y)+(y/(1+y)-s)-t*Real.log (y/s) < active e t y := by
  have hh := Real.log_lt_sub_one_of_pos (div_pos hs ht) (mt (div_eq_one_iff_eq ht.ne').mp hne)
  rw [Real.log_div hs.ne' ht.ne'] at hh
  have hh' := (lt_div_iff₀ ht).mp (lt_sub_iff_add_lt.mp hh)
  unfold active
  rw [Real.log_div hy.ne' hs.ne', Real.log_div hy.ne' ht.ne']
  linarith

theorem active_strict {x t e y : ℝ} (h : Interior e x) (heq : t = threshold e x)
    (hz : balance e x = 0) (hy : t ≤ y) (hn : y ≠ x) :
    active e t y < e*K e := by
  have hx := h.upper
  have he : e < t := by rw [heq]; exact h.larger
  have ht := h.epsilon.trans he
  have hbig : t < (t-e)*x*x := by rw [heq]; exact h.right
  have hb : active e t t < e*K e := by
    have ht' : lower e-1 < t := by rw [heq]; exact h.below
    simpa [active,div_self ht.ne'] using inactive_strict h.epsilon ht.le ht'.ne'
  have ha : active e t x = e*K e := by
    rw [heq]
    unfold balance excess at hz
    unfold active
    linarith
  have mvt (a b : ℝ) (h1 : 0 < a) (hab : a < b) :
      ∃ u ∈ Set.Ioo a b, active e t b - active e t a =
        (x-u)*((t-e)*x*u-t)/(x*u*(1+u)^2) * (b-a) := by
    obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope (active e t)
      (fun y => (threshold e y - t)/y) hab
      (fun u hu => (active_deriv ht (h1.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => active_deriv ht (h1.trans hu.1))
    have hp := h1.trans hu.1
    refine ⟨u,hu,?_⟩
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp hd,heq]
    unfold threshold
    field_simp
    ring
  have hcoef : 0 < (t-e)*x := mul_pos (sub_pos.mpr he) hx
  have hyp := ht.trans_le hy
  rcases hn.lt_or_gt with hlt|hlt
  · by_cases hh : (t-e)*x*y ≤ t
    · rcases hy.eq_or_lt with h'|h'
      · rwa [← h']
      obtain ⟨u,hu,hd⟩ := mvt t y ht h'
      have hp := ht.trans hu.1
      apply lt_of_le_of_lt _ hb
      apply sub_nonpos.mp
      rw [hd]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hu.2.trans hlt).le)
          (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hu.2.le hcoef.le).trans hh)))
          (by positivity)) (sub_nonneg.mpr hy)
    · rw [← ha]
      obtain ⟨u,hu,hd⟩ := mvt y x hyp hlt
      have hp := hyp.trans hu.1
      apply sub_pos.mp
      rw [hd]
      have h1 := sub_pos.mpr hu.2
      have h2 := sub_pos.mpr ((lt_of_not_ge hh).trans (mul_lt_mul_of_pos_left hu.1 hcoef))
      have h3 := sub_pos.mpr hlt
      positivity
  · rw [← ha]
    obtain ⟨u,hu,hd⟩ := mvt x y hx hlt
    have hp := hx.trans hu.1
    apply sub_neg.mp
    rw [hd]
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.mpr hu.1)
        (sub_pos.mpr (hbig.trans (mul_lt_mul_of_pos_left hu.1 hcoef))))
        (by positivity)) (sub_pos.mpr hlt)

theorem active_equality {x t e y s : ℝ} (h : Interior e x) (heq : t = threshold e x)
    (hz : balance e x = 0) (hs : 0 < s) (hy : s < y)
    (hh : e*Real.log (1+y)+(y/(1+y)-s)-t*Real.log (y/s) = e*K e) :
    s = t ∧ y = x := by
  have ht : 0 < t := by rw [heq]; exact h.epsilon.trans h.larger
  have hp := hs.trans hy
  rcases le_or_gt t y with hty|hty
  · have hb : active e t y ≤ e*K e := by
      rw [heq] at ht hty ⊢
      exact contact_support h.epsilon.le h.upper ht h.larger rfl h.right hz ht hty
    have hst : s = t := by
      by_contra hn
      exact (active_move_strict (e := e) ht hs hp hn).not_ge (hb.trans_eq hh.symm)
    refine ⟨hst,?_⟩
    by_contra hne
    exact (active_strict h heq hz hty hne).not_ge
      (hh.ge.trans (active_move ht hs hp))
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hs hp)
    rw [Real.log_div hs.ne' hp.ne'] at hlog
    have hu := (le_div_iff₀ hp).mp (le_sub_iff_add_le.mp hlog)
    have hn := Real.log_pos ((one_lt_div hs).mpr hy)
    rw [Real.log_div hp.ne' hs.ne'] at hn hh
    linarith [inactive_bound h.epsilon.le hp.le, mul_pos (sub_pos.mpr hty) hn]

def pairWeight (a s b : ℝ) := (a^2/(1+a))/(a^2/(1+a) + b/(1+b) - s)

def pairValue (a s b : ℝ) :=
  (1-pairWeight a s b)*Real.log (1+a) + pairWeight a s b*Real.log (s*(1+b)/b)

/-- The two-point optimization domain in Theorem 1, including the allowed
boundary a = s. The strict inequality for b guarantees a positive high slack. -/
structure Feasible (L a s b : ℝ) : Prop where
  low : 0 < a
  le : a ≤ s
  lt : s < 1
  large : s/(1-s) < b
  full : pairWeight a s b * Real.log (b/s) = L

theorem pair_canonical {L : ℝ} (hL : 0 < L) :
    let m := mu L
    let e := parameter m
    Feasible L (lower e-1) (level m) (high m) ∧
    pairValue (lower e-1) (level m) (high m) = optimum L := by
  obtain ⟨hm,hb⟩ := mu_spec hL
  have h := admissible hm
  have hl := lower_gt h.epsilon
  have hx := h.upper
  have ht := level_eq hm
  have hn := level_pos hm
  have hw : pairWeight (lower (parameter (mu L))-1) (level (mu L)) (high (mu L)) =
      weight (mu L) := by
    unfold pairWeight weight cost excess
    rw [ht, show 1+(lower (parameter (mu L))-1)=lower (parameter (mu L)) by ring,add_sub_assoc]
  have hr : weight (mu L) * Real.log (high (mu L)/level (mu L)) = L := by
    rw [ht]
    exact hb
  constructor
  · refine ⟨sub_pos.mpr hl, by rw [ht]; exact h.below.le, by rw [ht]; exact h.lt_one,?_,?_⟩
    · rw [ht,div_lt_iff₀ (sub_pos.mpr h.lt_one)]
      have hh := (lt_div_iff₀ (by positivity)).mp (sub_pos.mp h.mass)
      linarith
    · rw [hw,hr]
  · have he : optimum L = candidate (parameter (mu L)) (high (mu L)) := by
      have hh := candidate_max h (high_spec hm).2
      change IsGreatest (values (budget (mu L))) _ at hh
      rw [hb] at hh
      exact hh.csSup_eq
    unfold pairValue
    rw [hw,he,show 1+(lower (parameter (mu L))-1)=lower (parameter (mu L)) by ring]
    change _ = (1-weight (mu L))*Real.log (lower (parameter (mu L))) +
      weight (mu L)*Real.log (1+high (mu L)) - budget (mu L)
    rw [← hr.trans hb.symm,Real.log_div (by positivity) hx.ne', Real.log_mul hn.ne' (by positivity),
      Real.log_div hx.ne' hn.ne']
    ring

theorem pair_unique {L a s b : ℝ} (hL : 0 < L) (h : Feasible L a s b)
    (hv : pairValue a s b = optimum L) :
    a = lower (parameter (mu L))-1 ∧ s = level (mu L) ∧ b = high (mu L) := by
  obtain ⟨hm,hb⟩ := mu_spec hL
  let m := mu L
  let e := parameter m
  let x := high m
  let t := level m
  let w := pairWeight a s b
  have ha := h.low
  have hs := ha.trans_le h.le
  have hy := h.large
  have h₁ := sub_pos.mpr h.lt
  have hsb : s < b := (show s < s/(1-s) by rw [lt_div_iff₀ h₁]; nlinarith).trans hy
  have hbp := hs.trans hsb
  have hhigh : 0 < b/(1+b)-s := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ h₁).mp hy]
  have hc : 0 < a^2/(1+a) := by positivity
  have hd : 0 < a^2/(1+a)+b/(1+b)-s := by linarith
  have hw : 0 < w := div_pos hc hd
  have hw1 : w < 1 := (div_lt_one hd).2 (by linarith)
  have he := admissible hm
  have hz : balance e x = 0 := (high_spec hm).2
  have ht : t = threshold e x := level_eq hm
  have hlow := inactive_bound he.epsilon.le ha.le
  have hup : e*Real.log (1+b)+(b/(1+b)-s)-t*Real.log (b/s) ≤ e*K e := by
    rw [ht]
    exact contact_support he.epsilon.le he.upper (he.epsilon.trans he.larger)
      he.larger rfl he.right hz hs hsb.le
  have hbal : (1-w)*(a/(1+a)-a) + w*(b/(1+b)-s) = 0 := by
    have hh : a/(1+a)-a = -(a^2/(1+a)) := by field_simp; ring
    rw [hh]
    have hq : w * (a^2/(1+a)+b/(1+b)-s) = a^2/(1+a) := div_mul_cancel₀ _ hd.ne'
    linarith
  have hv' : (1-w)*Real.log (1+a) + w*Real.log (1+b) = K e + m*L := by
    unfold pairValue at hv
    rw [optimum_eq hL, Real.log_div (by positivity) hbp.ne',
      Real.log_mul hs.ne' (by positivity)] at hv
    have hfull := h.full
    rw [Real.log_div hbp.ne' hs.ne'] at hfull
    unfold w e m
    unfold dual at hv
    linarith
  have hsum :
      (1-w)*(e*Real.log (1+a)+(a/(1+a)-a)) +
      w*(e*Real.log (1+b)+(b/(1+b)-s)-t*Real.log (b/s)) = e*K e := by
    have ht' : t = m*e := rfl
    have hr : w*Real.log (b/s) = L := h.full
    rw [ht']
    linear_combination hbal + e*hv' - m*e*hr
  have hlow' : e*Real.log (1+a)+(a/(1+a)-a) ≤ e*K e := hlow
  refine ⟨?_,active_equality he ht hz hs hsb ?_⟩
  · by_contra ha'
    have hh := inactive_strict (e := e) he.epsilon ha.le ha'
    linarith [mul_lt_mul_of_pos_left hh (sub_pos.mpr hw1),mul_le_mul_of_nonneg_left hup hw.le]
  · apply le_antisymm hup
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_left hlow' (sub_nonneg.mpr hw1.le),
      mul_lt_mul_of_pos_left hh hw]

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## RootBound -/

namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

theorem log_square {a : ℝ} (ha : 0 < a) :
    Real.log (1+a)^2 ≤ a^2/(1+a) := by
  let f (u : ℝ) := u - 1/u - 2*Real.log u
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt f ((u-1)^2/u^2) u := by
    have h := hasDerivAt_id' u
    convert (h.sub ((hasDerivAt_const u (1:ℝ)).div h hu.ne')).sub
      ((h.log hu.ne').const_mul 2) using 1
    field_simp
    ring
  let t := Real.sqrt (1+a)
  have ht : 0 < t := by unfold t; positivity
  have hs : t^2 = 1+a := Real.sq_sqrt (by positivity)
  have ht1 : 1 < t := by nlinarith
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope f (fun y => (y-1)^2/y^2) ht1
    (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hd y (by linarith [hy.1]))
  have h0 : f 1 = 0 := by simp [f]
  have hv : 0 ≤ f t := by
    rw [h0,sub_zero] at h
    have hi : 0 ≤ (u-1)^2/u^2 := by positivity
    rw [h] at hi
    simpa using (le_div_iff₀ (sub_pos.mpr ht1)).mp hi
  have hlog : Real.log (1+a) = 2*Real.log t := by rw [← hs,sq,Real.log_mul ht.ne' ht.ne'];ring
  have h1 : Real.log (1+a) ≤ a/t := by
    rw [hlog,show a/t = t-1/t by field_simp; linarith]
    exact sub_nonneg.mp hv
  have h2 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 2
  rwa [div_pow, hs] at h2

theorem pair_root_bound {L a s b x : ℝ} (h : Feasible L a s b)
    (hx : 0 < x) (hr : x = 2 * Real.log (1+x)) :
    pairValue a s b < Real.sqrt (threshold 0 x * L) := by
  have ha := h.low
  have hs := ha.trans_le h.le
  have hy := h.large
  have h₁ := sub_pos.mpr h.lt
  have hsb : s < b := (show s < s/(1-s) by rw [lt_div_iff₀ h₁]; nlinarith).trans hy
  have hbp := hs.trans hsb
  have hhigh : 0 < b/(1+b)-s := by
    rw [sub_pos,lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ h₁).mp hy]
  have hc : 0 < a^2/(1+a) := by positivity
  have hd : 0 < a^2/(1+a)+b/(1+b)-s := by linarith
  let w := pairWeight a s b
  have hw : 0 < w := div_pos hc hd
  have hw1 : w < 1 := (div_lt_one hd).2 (by linarith)
  have hp := sub_pos.mpr hw1
  have hlog : Real.log (s*(1+b)/b) < 0 := by
    apply Real.log_neg (by positivity)
    rw [div_lt_one hbp]
    linarith [(div_lt_iff₀ h₁).mp hy]
  apply lt_of_lt_of_le (show pairValue a s b < (1-w)*Real.log (1+a) from
    add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hw hlog))
  have hbal : (1-w)*(a^2/(1+a)) = w*(b/(1+b)-s) := by
    have hq : w * (a^2/(1+a)+b/(1+b)-s) = a^2/(1+a) := div_mul_cancel₀ _ hd.ne'
    linarith
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  calc
    _ ≤ (1-w)^2*(a^2/(1+a)) := mul_le_mul_of_nonneg_left (log_square ha) (sq_nonneg _)
    _ ≤ (1-w)*(a^2/(1+a)) := mul_le_mul_of_nonneg_right (by nlinarith) hc.le
    _ = _ := hbal
    _ ≤ w*(threshold 0 x * Real.log (b/s)) :=
      mul_le_mul_of_nonneg_left (psi_bound hx hr hs hsb.le) hw.le
    _ = _ := by rw [← h.full]; unfold w; ring

theorem price_root_bound {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (hz : x = 2*Real.log (1+x)) :
    price r < Real.sqrt (threshold 0 x / scale) * Real.sqrt r := by
  obtain ⟨hf,he⟩ := pair_canonical (mul_pos scale_pos hr)
  have hh := pair_root_bound hf hx hz
  rw [he] at hh
  have hp := scale_pos
  have ht : 0 < threshold 0 x := by simp [threshold]; positivity
  unfold price
  apply lt_of_lt_of_eq ((div_lt_div_iff_of_pos_right hp).mpr hh)
  rw [← Real.sqrt_mul (by positivity)]
  conv_lhs => rhs; rw [← Real.sqrt_sq hp.le]
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization

/-! ## Rational -/

open Filter Topology
namespace InfoTheory.PaperProofs.MetricUniversalVectorQuantization

def inverseCost (v : ℝ) := (v+Real.sqrt (v^2+4*v))/2

theorem inverseCost_pos {v : ℝ} (hv : 0 < v) : 0 < inverseCost v := by
  unfold inverseCost
  positivity

theorem inverseCost_right {v : ℝ} (hv : 0 < v) :
    (inverseCost v)^2/(1+inverseCost v) = v := by
  rw [div_eq_iff (by linarith [inverseCost_pos hv] : 1+inverseCost v ≠ 0)]
  unfold inverseCost
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ v^2+4*v)]

theorem inverseCost_left {a : ℝ} (ha : 0 < a) :
    inverseCost (a^2/(1+a)) = a := by
  have hs : Real.sqrt ((a^2/(1+a))^2+4*(a^2/(1+a))) = a*(2+a)/(1+a) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    ring
  unfold inverseCost
  rw [hs]
  field_simp
  ring

/-- Perturb only the rational mass, compensating with both atom locations.
The rate and mean slack constraints remain exact, even before taking a limit. -/
theorem rational_pair {L z : ℝ} (hL : 0 < L) (hz : z < optimum L) :
    ∃ (q : ℚ) (a s b : ℝ), 0 < (q:ℝ) ∧ (q:ℝ) < 1 ∧ 0 < a ∧ a < s ∧ s < 1 ∧
      s < b ∧ (1-q)*slack s a + q*slack s b = 0 ∧
      (1-q)*atomRate s a + q*atomRate s b = L ∧
      z < (1-q)*Real.log (1+a)+q*Real.log (1+b)-L := by
  let m := mu L
  let a := lower (parameter m)-1
  let s := level m
  let b := high m
  let w := pairWeight a s b
  obtain ⟨h,hv⟩ : Feasible L a s b ∧ pairValue a s b = optimum L := pair_canonical hL
  have hm := (mu_spec hL).1
  have ha := h.low
  have hs := ha.trans_le h.le
  have hal : a < s := by
    unfold s
    rw [level_eq hm]
    exact (admissible hm).below
  have ht := h.lt
  have hb : 0 < b := (div_pos hs (sub_pos.mpr ht)).trans h.large
  have hh : s < b/(1+b) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (sub_pos.mpr ht)).mp h.large]
  have hsb : s < b := by
    rw [lt_div_iff₀ (by positivity)] at hh
    nlinarith
  have hd : 0 < a^2/(1+a)+b/(1+b)-s := by linarith [show 0 < a^2/(1+a) by positivity]
  have hw : 0 < w := div_pos (by positivity) hd
  have hu : w < 1 := by unfold w pairWeight; rw [div_lt_iff₀ hd]; linarith
  let B (v : ℝ) := s*Real.exp (L/v)
  let C (v : ℝ) := v*(B v/(1+B v)-s)/(1-v)
  let A (v : ℝ) := inverseCost (C v)
  let G (v : ℝ) := (1-v)*Real.log (1+A v)+v*Real.log (1+B v)-L
  have hr : w*Real.log (b/s) = L := h.full
  have hB : B w = b := by
    unfold B
    rw [← hr,mul_div_cancel_left₀ _ hw.ne',Real.exp_log (by positivity)]
    field_simp
  have hC : C w = a^2/(1+a) := by
    unfold C
    rw [hB,div_eq_iff (sub_pos.mpr hu).ne']
    have hww : w = (a^2/(1+a))/(a^2/(1+a)+b/(1+b)-s) := rfl
    linarith [(eq_div_iff hd.ne').mp hww]
  have hA : A w = a := by unfold A; rw [hC,inverseCost_left ha]
  have hG : z < G w := by
    unfold G
    rw [hA,hB,← hr,Real.log_div hb.ne' hs.ne']
    rw [← hv,pairValue,Real.log_div (by positivity) hb.ne',Real.log_mul hs.ne' (by positivity)] at hz
    unfold w
    linarith
  have cb : ContinuousAt B w := by unfold B; fun_prop (disch := positivity)
  have cn : 1+B w ≠ 0 := by rw [hB]; positivity
  have cm : 1-w ≠ 0 := (sub_pos.mpr hu).ne'
  have cc : ContinuousAt C w := by unfold C; fun_prop (disch := assumption)
  have ca : ContinuousAt A w := by unfold A inverseCost; fun_prop
  have cp : 1+A w ≠ 0 := by rw [hA]; positivity
  have cg : ContinuousAt G w := by unfold G; fun_prop (disch := assumption)
  obtain ⟨f,_,_,hf⟩ := Real.exists_seq_rat_strictMono_tendsto w
  have he : ∀ᶠ i in atTop, 0 < (f i:ℝ) ∧ (f i:ℝ) < 1 ∧ 0 < C (f i) ∧
      A (f i) < s ∧ s < B (f i) ∧ z < G (f i) := by
    exact (hf.eventually (lt_mem_nhds hw)).and
      ((hf.eventually (gt_mem_nhds hu)).and
      (((cc.tendsto.comp hf).eventually (lt_mem_nhds (by rw [hC]; positivity : 0 < C w))).and
      (((ca.tendsto.comp hf).eventually (gt_mem_nhds (hA.symm ▸ hal : A w < s))).and
      (((cb.tendsto.comp hf).eventually (lt_mem_nhds (hB.symm ▸ hsb : s < B w))).and
      ((cg.tendsto.comp hf).eventually (lt_mem_nhds hG))))))
  obtain ⟨i,hq,hq',hc,has,hbs,hg⟩ := he.exists
  refine ⟨f i,A (f i),s,B (f i),hq,hq',inverseCost_pos hc,has,ht,hbs,?_,?_,hg⟩
  · rw [slack,slack,min_eq_left has.le,min_eq_right hbs.le]
    have hx := inverseCost_pos hc
    rw [show A (f i)/(1+A (f i))-A (f i) = -C (f i) by
      unfold A; have hi := inverseCost_right hc; rw [div_eq_iff (by positivity)] at hi; field_simp; nlinarith]
    unfold C
    field_simp
    ring
  · simp only [atomRate,has.le,↓reduceIte,hbs.not_ge]
    unfold B
    rw [mul_div_cancel_left₀ _ hs.ne',Real.log_exp,mul_div_cancel₀ _ hq.ne']
    ring


theorem empirical {q : ℚ} (hq : 0 < (q:ℝ)) (hu : (q:ℝ) < 1) (a b : ℝ)
    {n : ℕ} (hn : 0 < n) (hd : q.den ∣ n) :
    ∃ x : Fin n → ℝ, (∀ i, x i = a ∨ x i = b) ∧
      ∀ f : ℝ → ℝ, (∑ i, f (x i))/n = (1-q)*f a+q*f b := by
  classical
  obtain ⟨m,rfl⟩ := hd
  let k := q.num.toNat*m
  have hm := Nat.pos_of_mul_pos_left hn
  have hden := q.den_pos
  have hp : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hq.le)
  have hq' : (q:ℝ) = (k:ℝ)/((q.den*m:ℕ):ℝ) := by
    unfold k
    rw [Rat.cast_def,Nat.cast_mul,Nat.cast_mul,← Int.cast_natCast q.num.toNat,Int.toNat_of_nonneg hp]
    field_simp
  have hkn : k ≤ q.den*m := by
    rw [hq',div_lt_iff₀ (by positivity),one_mul] at hu
    exact_mod_cast hu.le
  obtain ⟨S,_,hs⟩ := Finset.exists_subset_card_eq
    (show k ≤ (Finset.univ : Finset (Fin (q.den*m))).card by simpa using hkn)
  let x : Fin (q.den*m) → ℝ := fun i => if i ∈ S then b else a
  refine ⟨x,fun i => by unfold x; split <;> simp,?_⟩
  intro f
  have hh (i : Fin (q.den*m)) :
      f (x i) = f a + (if i ∈ S then f b-f a else 0) := by
    unfold x; split <;> ring
  simp only [hh,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter,
    Finset.sum_const,hs,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hq']
  field_simp
  ring

/-- Exact reverse-waterfilling and random-coding matching for arbitrarily
large dimensions divisible by one denominator. -/
theorem matching_spectra {L z : ℝ} (hL : 0 < L) (hz : z < optimum L) :
    ∃ (m : ℕ) (s a B : ℝ), 0 < m ∧ 0 < s ∧ 0 < a ∧ 0 < B ∧
      ∀ n : ℕ, 0 < n → m ∣ n → ∃ x : Fin n → ℝ, (∀ i, 0 < x i ∧ x i ≤ B) ∧
        (∑ i, x i) = n ∧ (∑ i, atomRate a (x i))/n = L ∧
        (∑ i, x i/(1+s*x i)) = (∑ i, min (x i) a) ∧
        z < (∑ i, Real.log (1+s*x i))/n - L := by
  obtain ⟨q,u,t,v,hq,hq',hu,hut,_,htv,hh,hr,hz'⟩ := rational_pair hL hz
  have ht := hu.trans hut
  have hv := ht.trans htv
  let s := (1-q)*u+q*v
  have hs : 0 < s := by
    have h := sub_pos.mpr hq'
    unfold s
    positivity
  refine ⟨q.den,s,t/s,v/s,q.den_pos,hs,by positivity,by positivity,?_⟩
  intro n hn hd
  obtain ⟨y,hy,hf⟩ := empirical hq hq' u v hn hd
  have hdim : 0 < (n:ℝ) := by exact_mod_cast hn
  have hy' (i : Fin n) : 0 < y i ∧ y i ≤ v := by
    rcases hy i with h|h <;> rw [h] <;> constructor <;> linarith
  refine ⟨fun i => y i/s,fun i => ⟨div_pos (hy' i).1 hs,
    div_le_div_of_nonneg_right (hy' i).2 hs.le⟩,?_,?_,?_,?_⟩
  · have hsy : (∑ i, y i)/n = s := hf id
    rw [← Finset.sum_div,(div_eq_iff hdim.ne').mp hsy,mul_div_cancel_left₀ _ hs.ne']
  · have hi (i : Fin n) : atomRate (t/s) (y i/s) = atomRate t (y i) := by
      simp only [atomRate,div_le_div_iff_of_pos_right hs,div_div_div_cancel_right₀ hs.ne']
    simp only [hi]
    exact (hf (atomRate t)).trans hr
  · have hk := (hf (slack t)).trans hh
    rw [div_eq_zero_iff] at hk
    have hk' := hk.resolve_right hdim.ne'
    simp only [slack,Finset.sum_sub_distrib,sub_eq_zero] at hk'
    have hi (i : Fin n) : (y i/s)/(1+s*(y i/s)) = (y i/(1+y i))/s := by
      rw [mul_div_cancel₀ _ hs.ne',div_right_comm]
    simp only [hi,min_div_div_right hs.le,← Finset.sum_div,hk']
  · simp only [mul_div_cancel₀ _ hs.ne']
    rw [hf (fun z => Real.log (1+z))]
    exact hz'

end InfoTheory.PaperProofs.MetricUniversalVectorQuantization
