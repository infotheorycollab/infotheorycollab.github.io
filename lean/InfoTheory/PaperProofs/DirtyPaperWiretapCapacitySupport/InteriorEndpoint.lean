import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.EstimatorComparison
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Binning
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Comparison

/-! The interior finite-block converse, from the raw moments and normalized
state law to the paper's scalar endpoint. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 1000000

/-- The matched residual input variance equals the penalty on the
positive-tradeoff branch. The last identity is the endpoint matching
condition at the weaker receiver. -/
theorem interior_matching {P Q B v k : ℝ} (hB : 0 < B)
    (hp : (v,k) ∈ feasible P Q) (hr : 0 < v-k^2) (hw : 0 < tradeoff B (v,k)) :
    let l := equalityParameter B (v,k)
    let r := v-k^2
    let u := r+(k-l)^2
    0 < l ∧ penalty B (v,k) * u = l^2*r ∧ (1+1/B*v)*r = u+1/B*l^2*r := by
  intro l r u
  let s := Real.sqrt (v+B)
  let D := s-k
  let w := tradeoff B (v,k)
  have hv : 0 ≤ v := hp.1
  have hs : s^2 = v+B := Real.sq_sqrt (by positivity)
  have hD : 0 < D := sub_pos.mpr (hp.2.2.1.trans_lt (Real.sqrt_lt_sqrt hv (by linarith)))
  have hl : l*D = w := div_mul_cancel₀ _ hD.ne'
  have hr' : 0 < r := hr
  have hden : B-2*w = D^2+r := (comparison_denominator hB hp).1
  have hx : (k-l)*D = r := by
    rw [sub_mul, hl]
    change k*(s-k)-(k*s-v) = v-k^2
    ring
  have hU : u*D^2 = r*(B-2*w) := by
    unfold u
    rw [add_mul, ← mul_pow, hx, hden]
    ring
  have hw' : 0 < B-2*w := by rw [hden]; positivity
  refine ⟨div_pos hw hD, ?_, ?_⟩
  · change max w 0 ^ 2 / (B-2*w) * u = _
    rw [max_eq_left (show 0 ≤ w from hw.le)]
    change w^2 / (B-2*w) * u = l^2*r
    apply mul_right_cancel₀ (pow_ne_zero 2 hD.ne')
    rw [mul_assoc, hU, div_mul_eq_mul_div, div_eq_iff hw'.ne']
    rw [← hl]
    ring
  · have hlin : (k-l)*s = v-l*k := by
      change l*(s-k) = k*s-v at hl
      linarith
    have hsq := congrArg (fun z : ℝ => z^2) hlin
    change ((k-l)*s)^2 = (v-l*k)^2 at hsq
    rw [mul_pow, hs] at hsq
    unfold u r
    field_simp
    linarith only [hsq]

def interiorCurve (v r u d t : ℝ) : ℝ :=
  Real.log (1+t*v)/2 + Real.log (r/u)/2 - Real.log (1+t*d)/2

theorem interiorCurve_derivative (v r u d t : ℝ) (hv : 0 ≤ v) (hd : 0 ≤ d) (ht : 0 < t) :
    HasDerivAt (interiorCurve v r u d) ((v/(1+t*v)-d/(1+t*d))/2) t := by
  have h (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun z => Real.log (1+z*x)/2) (x/(1+t*x)/2) t := by
    have hp : 0 < 1+t*x := by positivity
    have h' := (((hasDerivAt_id t).mul_const x).const_add 1).log hp.ne'
    simpa only [id, one_mul] using h'.div_const 2
  rw [sub_div]
  exact ((h v hv).add_const (Real.log (r/u)/2)).sub (h d hd)

theorem interiorCurve_pivot (v r u d l t : ℝ) (hr : 0 < r) (hu : 0 < u)
    (hd : 0 ≤ d) (ht : 0 < t) (he : d*u = l^2*r) :
    interiorCurve v r u d t =
      Real.log (1+t*v)/2 + Real.log (r/(u+t*l^2*r))/2 ∧
      d/(1+t*d) = l^2*(r/(u+t*l^2*r)) := by
  have hD : 0 < 1+t*d := by positivity
  have hx : u+t*l^2*r = u*(1+t*d) := by
    rw [mul_assoc t (l^2) r, ← he]
    ring
  rw [hx]
  constructor
  · unfold interiorCurve
    rw [← div_div, Real.log_div (div_pos hr hu).ne' hD.ne']
    ring
  · rw [← mul_div_assoc, ← he]
    field_simp

theorem interiorCurve_zero (v r u d l B : ℝ) (hv : 0 ≤ v) (hr : 0 < r)
    (hu : 0 < u) (hd : 0 ≤ d) (hB : 0 < B) (he : d*u = l^2*r)
    (hmatch : (1+1/B*v)*r = u+1/B*l^2*r) :
    interiorCurve v r u d (1/B) = 0 := by
  rw [(interiorCurve_pivot v r u d l _ hr hu hd (by positivity) he).1,
    ← hmatch, show r / ((1+1/B*v)*r) = (1+1/B*v)⁻¹ by field_simp, Real.log_inv]
  ring

theorem interiorCurve_endpoints (v r u d A B : ℝ)
    (hzero : interiorCurve v r u d (1/B) = 0) :
    interiorCurve v r u d (1/A) = wiretapRate A B v - wiretapRate A B d := by
  unfold interiorCurve at hzero ⊢
  unfold wiretapRate gaussianRate
  have h (x y : ℝ) : 1/x*y = y/x := by rw [div_mul_eq_mul_div, one_mul]
  simp only [h] at hzero ⊢
  linarith

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
  [Fintype M] [MeasurableSingletonClass M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- The exact n-letter endpoint comparison in the interior, without
assuming Gaussianity of the input or deterministic encoding. -/
theorem message_interior_endpoint (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v k : ℝ) (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hkt : corr μ G T = k)
    {P Q A B : ℝ} (hA : 0 < A) (hAB : A < B) (hfeas : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) (hw : 0 < tradeoff B (v,k)) (hwA : tradeoff B (v,k) < A) :
    let ν := μ.map fun x => (m x,T x)
    messageGainRate ν (1/A) - messageGainRate ν (1/B) ≤ phi A B (v,k) := by
  intro ν
  let r := v-k^2
  let l := equalityParameter B (v,k)
  let u := r+(k-l)^2
  let d := penalty B (v,k)
  let g := interiorCurve v r u d
  let F := messageGainRate ν
  have hB : 0 < B := hA.trans hAB
  have hv : 0 ≤ v := hfeas.1
  have hr' : 0 < r := hr
  have hu : 0 < u := by unfold u; positivity
  have hd : 0 ≤ d := (comparison_denominator hB hfeas).2.2.2
  have hl : 0 < l ∧ d*u = l^2*r ∧ (1+1/B*v)*r = u+1/B*l^2*r :=
    interior_matching hB hfeas hr hw
  have hgb : g (1/B) = 0 := interiorCurve_zero v r u d l B hv hr hu hd hB hl.2.1 hl.2.2
  have hga : g (1/A) = phi A B (v,k) := by
    rw [phi, if_pos hwA.le]
    exact interiorCurve_endpoints v r u d A B hgb
  have hlA : l < k / (1 + r/A) := by
    change equalityParameter B (v,k) < costaParameter A (v,k)
    exact lt_of_not_ge (fun h => hwA.not_ge ((comparison_threshold hA hAB hfeas hr).1.mp h))
  have hba := one_div_lt_one_div_of_lt hA hAB
  have hb : 0 < 1/B := by positivity
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  have hs : ν.snd = μ.map T := by
    unfold ν
    rw [Measure.snd, Measure.map_map measurable_snd (hm.prodMk hT)]
    rfl
  have hp' : Integrable blockPower ν.snd := by rw [hs]; exact hp
  have hF (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ F t :=
    (messageGainRate_derivative hI hn ν hp' ht).differentiableAt
  have hg (t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ g t :=
    (interiorCurve_derivative v r u d t hv hd ht).differentiableAt
  rw [← hga]
  refine interior_endpoint_comparison (F := F) (g := g) hba
    (fun t ht => (hF t (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (hb.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hF t (hb.trans ht.1)) (fun t ht => hg t (hb.trans ht.1))
    (div_nonneg ENNReal.toReal_nonneg (by positivity)) hgb ?_
  intro t ht hcross
  have ht' := hb.trans ht.1
  have hk : l*(1+t*r) < k := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+r/A)).mp hlA
    have htr : t*r ≤ r/A := by
      rw [div_eq_mul_inv, mul_comm r, ← one_div]
      exact mul_le_mul_of_nonneg_right ht.2.le hr'.le
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) htr) hl.1.le).trans_lt h
  have hx := interiorCurve_pivot v r u d l t hr hu hd ht' hl.2.1
  have hcross' : Real.log (1+t*v)/2 + Real.log (r/(u+t*l^2*r))/2 ≤ F t :=
    hx.1.symm.trans_le hcross
  have hder := (message_interior_estimator_comparison hI hn μ T hT t G m hG hm
    hind hstd v k l hr ht' hl.1 hk hp hpow hkt hcross').2
  change 2 * deriv F t ≤ v/(1+t*v) - l^2*(r/(u+t*l^2*r)) at hder
  unfold g
  rw [(interiorCurve_derivative v r u d t hv hd ht').deriv, hx.2]
  linarith only [hder]

/-- Difference of the two wiretap log-rate increments from the weak receiver. -/
def interiorComparisonCurve (B v k t : ℝ) :=
  (Real.log (1+t*v) - Real.log (1+v/B))/2 -
  (Real.log (1+t*penalty B (v,k)) - Real.log (1+penalty B (v,k)/B))/2

theorem interiorComparisonCurve_eq (B v k r u : ℝ)
    (hzero : interiorCurve v r u (penalty B (v,k)) (1/B) = 0) :
    interiorComparisonCurve B v k = interiorCurve v r u (penalty B (v,k)) := by
  funext t
  unfold interiorComparisonCurve interiorCurve
  unfold interiorCurve at hzero
  have h (x : ℝ) : 1/B*x = x/B := by rw [div_mul_eq_mul_div, one_mul]
  simp only [h] at hzero
  linarith

/-- Both conditional-mean risks and the actual message slope at each
crossing of the log-rate comparison curve. -/
theorem message_interior_crossing (hI : GuoShamaiVerdu2005FiniteVectorIMMSE)
    (hn : 0 < n) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (G : Ω → V) (m : Ω → M)
    (hG : Measurable G) (hm : Measurable m)
    (hind : μ.map (fun x => (G x, m x)) = (μ.map G).prod (μ.map m))
    (hstd : μ.map G = Measure.pi (fun _ : Fin n => gaussianReal 0 1))
    (v k : ℝ) (hp : Integrable blockPower (μ.map T))
    (hpow : (∫ x, blockPower x ∂μ.map T) = n*v) (hkt : corr μ G T = k)
    {P Q A B : ℝ} (hA : 0 < A) (hAB : A < B) (hfeas : (v,k) ∈ feasible P Q)
    (hr : 0 < v-k^2) (hw : 0 < tradeoff B (v,k)) (hwA : tradeoff B (v,k) < A)
    {t : ℝ} (ht : t ∈ Ioo (1/B) (1/A)) :
    let ν := μ.map fun x => (m x,T x)
    let F := messageGainRate ν
    let g := interiorComparisonCurve B v k
    let r := v-k^2
    let l := equalityParameter B (v,k)
    let eStar := r/(r+(k-l)^2+t*l^2*r)
    let J := (stateGainLaw μ T hT t G m).map Prod.swap
    let K := messageObservationJoint ν t
    g t ≤ F t →
      eStar ≤ (∫ z, blockPower (z.2 - statePosterior J z) ∂J) / n ∧
      l^2*eStar ≤ (∫ z, blockPower (z.2 - statePosterior K z) ∂K) / n ∧
      deriv F t ≤ deriv g t := by
  intro ν F g r l eStar J K hcross
  let u := r+(k-l)^2
  let d := penalty B (v,k)
  have hB : 0 < B := hA.trans hAB
  have hv : 0 ≤ v := hfeas.1
  have hr' : 0 < r := hr
  have hu : 0 < u := by unfold u; positivity
  have hd : 0 ≤ d := (comparison_denominator hB hfeas).2.2.2
  have hl : 0 < l ∧ d*u = l^2*r ∧ (1+1/B*v)*r = u+1/B*l^2*r :=
    interior_matching hB hfeas hr hw
  have hgb := interiorCurve_zero v r u d l B hv hr hu hd hB hl.2.1 hl.2.2
  have hg : g = interiorCurve v r u d := interiorComparisonCurve_eq B v k r u hgb
  rw [hg] at hcross
  have hlA : l < k / (1 + r/A) := by
    change equalityParameter B (v,k) < costaParameter A (v,k)
    exact lt_of_not_ge (fun h => hwA.not_ge ((comparison_threshold hA hAB hfeas hr).1.mp h))
  have hb : 0 < 1/B := by positivity
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  have hs : ν.snd = μ.map T := by
    unfold ν
    rw [Measure.snd, Measure.map_map measurable_snd (hm.prodMk hT)]
    rfl
  have hp' : Integrable blockPower ν.snd := by rw [hs]; exact hp
  have ht' := hb.trans ht.1
  have hk : l*(1+t*r) < k := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+r/A)).mp hlA
    have htr : t*r ≤ r/A := by
      rw [div_eq_mul_inv, mul_comm r, ← one_div]
      exact mul_le_mul_of_nonneg_right ht.2.le hr'.le
    exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) htr) hl.1.le).trans_lt h
  have hx := interiorCurve_pivot v r u d l t hr hu hd ht' hl.2.1
  have hcross' : Real.log (1+t*v)/2 + Real.log (r/(u+t*l^2*r))/2 ≤ F t :=
    hx.1.symm.trans_le hcross
  obtain ⟨hmse,hder⟩ := message_interior_estimator_comparison hI hn μ T hT t G m hG hm
    hind hstd v k l hr ht' hl.1 hk hp hpow hkt hcross'
  obtain ⟨_,hepos,hlo,hmid,hup⟩ := state_posterior_budget hn μ T hT t G m
    hG hm hind hstd v hv ht'.le hp hpow
  have hstar : 0 < r/(u+t*l^2*r) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · apply (Real.log_le_log_iff hstar hepos).mp
    change Real.log (1+t*v)/2 + Real.log (r/(u+t*l^2*r))/2 ≤
      messageGainRate (μ.map fun x => (m x,T x)) t at hcross'
    linarith only [hlo,hmid,hup,hcross']
  · have heq : messageGainRisk ν t = (∫ z, blockPower (z.2 - statePosterior K z) ∂K) / n :=
      messageGainRisk_eq_conditionalMean ν hp' t
    exact hmse.trans_eq heq
  · change 2 * deriv F t ≤ v/(1+t*v) - l^2*(r/(u+t*l^2*r)) at hder
    rw [hg, (interiorCurve_derivative v r u d t hv hd ht').deriv, hx.2]
    linarith only [hder]

open Lean in
run_cmd do
  for decl in #[``message_interior_crossing, ``interiorComparisonCurve_eq,
      ``interior_matching, ``interiorCurve_derivative, ``interiorCurve_pivot,
      ``interiorCurve_zero, ``interiorCurve_endpoints, ``message_interior_endpoint] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
