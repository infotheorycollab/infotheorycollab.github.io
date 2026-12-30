import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Monotone

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

/-- Acute half-chords. -/
def acute := 1 / √(2:ℝ)

/-- The right side of Kabatiansky–Levenshtein (1978), (54), with
x = sin θ obtained from the half-chord s. -/
def KL (s : ℝ) :=
  let x := 2*s*√(1-s^2)
  let a := (1+x)/(2*x)
  let b := (1-x)/(2*x)
  a * logb 2 a - b * logb 2 b

/-- External literature input. See Kabatiansky and Levenshtein, Probl. Peredachi
Inf. 14(1), p. 20, Thm. 4 (54) and the maximization immediately following it.
The optimum is written in logarithmic units, with k = 2^c_KL. -/
structure KLPrior (k star : ℝ) : Prop where
  raw : ∀ s, 0 < s → s < acute → limsup (sphericalRate s) atTop ≤ KL s
  positive : 0 < star
  interior : star < acute
  attained : logb 2 k = logb 2 star + KL star
  minimum : ∀ s, 0 < s → s < acute → logb 2 k ≤ logb 2 s + KL s

/-- Numerically proved auxiliary inequalities. See the exact rational certificate
in attempts/sphere-packing-density-exponent/code/kl_transfer.py. -/
structure KLNumbers (k star : ℝ) : Prop where
  size : 1/2 ≤ k
  half : 1/2 ≤ star
  vacHalf : vac k < 1/2
  degree : vac k < sin ((51.0746:ℝ)*π/360)
  kiss : KL (1/2) < 0.40142
  middle : 0.40142 < tau 0.57
  upper : KL 0.57 < tau acute

variable {k star s t d : ℝ}

theorem acute_lt : acute < 1 := by
  rw [acute,div_lt_one (by positivity)]
  exact Real.one_lt_sqrt_two

theorem mid_lt : (0.57:ℝ) < acute := by
  rw [acute,lt_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg (2:ℝ)]

theorem tau_anti (hs : 0 < s) (ht : s ≤ t) : tau t ≤ tau s := by
  have hp := hs.trans_le ht
  unfold tau
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply logb_le_logb_of_le (by norm_num) (by positivity)
  exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by nlinarith)) _

theorem second_bound (h : KLPrior k star) (hk : 0 < k) (hs : 0 < s) (ht : s ≤ star) :
    Bhi s ≤ k ∧ limsup (sphericalRate s) atTop ≤ -logb 2 s + logb 2 k := by
  have hu := h.interior.trans acute_lt
  have hh := h.raw _ h.positive h.interior
  rw [(spherical_limits h.positive hu).2,rate_split h.positive (Bhi_pos h.positive hu)] at hh
  have hstar : Bhi star ≤ k :=
    (logb_le_logb (by norm_num : (1:ℝ) < 2) (Bhi_pos h.positive hu) hk).mp
      (by linarith [h.attained])
  have he : Bhi s ≤ k := by
    rcases ht.eq_or_lt with rfl|ht'
    · exact hstar
    · exact (slice_limits hs ht' hu).2.trans hstar
  rw [(spherical_limits hs (ht.trans_lt hu)).2, ← rate_split hs hk]
  exact ⟨he,rate_mono hs (Bhi_pos hs (ht.trans_lt hu)) he⟩

theorem vacuous_window (h : KLPrior k star) (hc : KLNumbers k star)
    (hs : 0 < s) (hu : s < acute) (hv : vac k ≤ s) :
    limsup (sphericalRate s) atTop ≤ tau s := by
  have hu' := hu.trans acute_lt
  rw [(spherical_limits hs hu').2]
  by_cases hh : s ≤ 1/2
  · have hk : 0 < k := by linarith [hc.size]
    exact vacuity hs hc.size hv (Bhi_pos hs hu') (second_bound h hk hs (hh.trans hc.half)).1
  have hh' := le_of_not_ge hh
  rcases le_total s 0.57 with he|he
  · have ha : 1/2 < acute := by linarith [mid_lt]
    have hb := h.raw _ (by norm_num) ha
    rw [(spherical_limits (by norm_num) (ha.trans acute_lt)).2] at hb
    exact (rate_anti (by norm_num) hh' hu').trans
      (hb.trans (hc.kiss.le.trans (hc.middle.le.trans (tau_anti hs he))))
  · have hb := h.raw _ (by norm_num) mid_lt
    rw [(spherical_limits (by norm_num) (mid_lt.trans acute_lt)).2] at hb
    exact (rate_anti (by norm_num) he hu').trans
      (hb.trans (hc.upper.le.trans (tau_anti hs hu.le)))

theorem kissing_bound (h : KLPrior k star) (hc : KLNumbers k star) :
    tau (1/2) = 1/2 ∧ limsup (sphericalRate (1/2)) atTop ≤ KL (1/2) ∧ KL (1/2) < 0.40142 := by
  refine ⟨?_,h.raw _ (by norm_num) (by linarith [mid_lt]),hc.kiss⟩
  rw [tau, show (1:ℝ)+1/(4*(1/2)^2) = 2 by norm_num, logb_self_eq_one (by norm_num),mul_one]

theorem improved_window (h : KLPrior k star) (hc : KLNumbers k star)
    (hd : Dhi ≤ d) (hk : d < k) :
    (0 < crit k d ∧ crit k d ≤ vac k) ∧
    ∀ s, 0 < s → s < crit k d →
      limsup (sphericalRate s) atTop ≤ rate (F d s) s ∧
      rate (F d s) s < -logb 2 s + logb 2 k ∧ -logb 2 s + logb 2 k ≤ KL s := by
  have hh := D_limits.1.trans D_limits.2
  have hr := crit_range (hh.trans hd) hk
  refine ⟨hr,?_⟩
  intro s hs ht
  have hu : s < acute := by linarith [ht.trans_le hr.2,hc.vacHalf,mid_lt]
  have hu' := hu.trans acute_lt
  rw [(spherical_limits hs hu').2]
  have he := reverse_transfer fixed_angle.2 hh hd hk hs hu' ht
  exact ⟨he.1, he.2, by linarith [h.minimum s hs hu]⟩

theorem vacuous_degrees (h : KLPrior k star) (hc : KLNumbers k star) {a : ℝ}
    (ha : 51.0746 ≤ a) (hb : a < 90) :
    limsup (sphericalRate (sin (a*π/360))) atTop ≤ tau (sin (a*π/360)) := by
  have hp : 0 < a := by linarith
  have hu : a*π/360 < π/4 := by nlinarith [pi_pos]
  have he : sin (π/4) = acute := by
    rw [sin_pi_div_four,acute,div_eq_div_iff (by norm_num) (by positivity)]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply vacuous_window h hc
  · exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  · rw [← he]
    exact strictMonoOn_sin ⟨by linarith [pi_pos,show 0 < a*π/360 by positivity],
      by linarith [pi_pos]⟩ ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ hu
  · exact hc.degree.le.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) (by nlinarith [pi_pos]))

open Lean in
run_cmd do
  for result in [``acute_lt, ``mid_lt, ``tau_anti, ``second_bound, ``vacuous_window, ``kissing_bound, ``improved_window, ``vacuous_degrees] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
