import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveRate

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

def num (x d : ℝ) := x*(x-2*d)*(1-(x-d))^2
def den (x d : ℝ) := (1-x)^2*(x-d)^2
def dx (x d : ℝ) := (Real.log (num x d) - Real.log (den x d)) / Real.log 2
def dd (x d : ℝ) :=
  2 / Real.log 2 * Real.log (d*(x-d)/((x-2*d)*(1-(x-d))))

lemma mass_der {p : ℝ} (hp : 0 < p) :
    HasDerivAt negPLogP (-(Real.log p + 1) / Real.log 2) p := by
  have h : HasDerivAt (fun t : ℝ => -t * Real.log t / Real.log 2)
      (-(Real.log p + 1) / Real.log 2) p := by
    convert (((hasDerivAt_id' p).neg.mul (Real.hasDerivAt_log hp.ne')).div_const
      (Real.log 2)) using 1 <;> try rfl
    simp only [Pi.neg_apply]; field_simp; ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hp] with y hy
  rw [negPLogP, if_neg (not_le.mpr hy),log2]
  ring

lemma bit_der {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    HasDerivAt binaryEntropy ((Real.log (1-p) - Real.log p) / Real.log 2) p := by
  convert (mass_der hp).add ((mass_der (sub_pos.mpr hu)).comp p
    ((hasDerivAt_id' p).const_sub 1)) using 1 <;> try rfl
  ring

set_option maxHeartbeats 800000 in
lemma rate_der {x d a b t : ℝ} {f g : ℝ → ℝ}
    (hd : 0 < d) (hl : 2*d < x) (hu : x ≤ 1/2)
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) (hx : f t = x) (hy : g t = d) :
    HasDerivAt (fun u => rate (f u) (g u)) (dx x d*a + dd x d*b) t := by
  subst x d
  have h1 : 0 < f t := by linarith
  have h2 : 0 < 1-f t := by linarith
  have h3 : 0 < f t-g t := by linarith
  have h4 : 0 < 1-(f t-g t) := by linarith
  have h5 := sub_pos.mpr hl
  have a1 := (bit_der h1 (by linarith)).comp t hf
  have a2 := (bit_der h3 (by linarith)).comp t (hf.sub hg)
  have a3 := (mass_der h2).comp t (hf.const_sub 1)
  have a4 := (mass_der hd).comp t hg
  have a5 := (mass_der h5).comp t (hf.sub (hg.const_mul 2))
  convert ((a1.const_sub 2).add (a2.const_mul 2)).sub (((a3.add a4).add a4).add a5)
    using 1 <;> try rfl
  unfold dx dd num den
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul hd.ne' h3.ne',Real.log_mul h5.ne' h4.ne',
      Real.log_mul (mul_pos h1 h5).ne' (by positivity),
      Real.log_mul h1.ne' h5.ne', Real.log_mul (pow_pos h2 2).ne' (pow_pos h3 2).ne',
      Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  ring

lemma diff (x d : ℝ) : num x d - den x d = -d * cubic d x := by
  unfold num den cubic
  ring

lemma dx_zero {t : ℝ} (ht : t ∈ Ioo 1 endpoint) : dx (p t) (D t) = 0 := by
  have h := diff (p t) (D t)
  rw [root ht,mul_zero] at h
  rw [dx,sub_eq_zero.mp h,sub_self,zero_div]

lemma dd_slope {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    dd (p t) (D t) = Parametric.slope t := by
  have hp : 0 < t := by linarith [ht.1]
  have hs : 0 < t-1 := by linarith [ht.1]
  have hu : 0 < t+1 := by linarith
  have he : p t - 2*D t = (t-1)/(t*(t^2+1)) := by
    rw [p_eq ht.1,opt_rat hp,D_eq ht.1]
    unfold dist z w
    field_simp; ring
  have hr : p t - D t = z t := by rw [p_eq ht.1,opt,D_eq ht.1,add_sub_cancel_right]
  have hv : 1-z t = (t+1)/(2*t) := by unfold z;field_simp;ring
  rw [dd,he,hr,hv,D_eq ht.1,Parametric.slope]
  congr 2
  unfold dist z w
  field_simp; ring

open Lean in
run_cmd do
  for n in #[``rate_der, ``dx_zero, ``dd_slope] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
