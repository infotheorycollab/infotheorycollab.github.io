import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveParam

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

def cubic (d x : ℝ) := d - 2*x*(x-d)*(1-x+d)

lemma expand (d x : ℝ) :
    cubic d x = 2*x^3 - 2*(1+2*d)*x^2 + 2*d*(1+d)*x + d := by unfold cubic; ring

lemma opt_rat {t : ℝ} (h : 0 < t) : opt t = t*(t-1)/(t^2+1) := by
  unfold opt dist z w
  field_simp; ring

lemma p_end : opt endpoint = 1/2 := by
  rw [opt_rat (by linarith [ends.1])]
  field_simp
  unfold endpoint
  nlinarith [sq]

lemma bounds {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    2*D t < p t ∧ p t < 1/2 := by
  have hp : 0 < t := by linarith [ht.1]
  rw [p_eq ht.1,D_eq ht.1,opt_rat hp]
  constructor
  · have he : t*(t-1)/(t^2+1) - 2*dist t = (t-1)/(t*(t^2+1)) := by
      unfold dist z w
      field_simp; ring
    exact sub_pos.mp (he.symm ▸ div_pos (sub_pos.mpr ht.1) (by positivity))
  · rw [div_lt_iff₀ (by positivity)]
    have h : t-1 < Real.sqrt 2 := by unfold endpoint at ht;linarith [ht.2]
    nlinarith [ht.1, sq]

lemma root {t : ℝ} (ht : t ∈ Ioo 1 endpoint) : cubic (D t) (p t) = 0 := by
  have hp : 0 < t := by linarith [ht.1]
  rw [cubic,p_eq ht.1,D_eq ht.1,opt,add_sub_cancel_right]
  have he : 1 - (z t + dist t) + dist t = 1 - z t := by ring
  rw [he]
  unfold dist z w
  field_simp; ring

lemma cubic_strict {d : ℝ} (hd : 0 < d) :
    StrictAntiOn (cubic d) (Icc (2*d) (1/2)) := by
  intro a ha b hb h
  have hs : (a-d)*(1-a+d) < (b-d)*(1-b+d) := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1+2*d-a-b by linarith [ha.2,hb.2])]
  unfold cubic
  rw [mul_assoc (2*b),mul_assoc (2*a)]
  apply sub_lt_sub_left
  exact mul_lt_mul_of_pos_left hs (by linarith [ha.1]) |>.trans
    (mul_lt_mul_of_pos_right (by linarith : 2*a < 2*b)
      (mul_pos (by linarith [hb.1]) (by linarith [hb.2])))

theorem unique {t x : ℝ} (ht : t ∈ Ioo 1 endpoint) (hx : x ∈ Ioo (2*D t) (1/2))
    (h : cubic (D t) x = 0) : x = p t :=
  (cubic_strict (D_maps ht).1).injOn (Ioo_subset_Icc_self hx)
    (Ioo_subset_Icc_self (bounds ht)) (h.trans (root ht).symm)

lemma benchmark : 2 ∈ Ioo (1:ℝ) endpoint ∧ D 2 = 3/20 ∧ p 2 = 2/5 ∧
    Parametric.slope 2 = -2 := by
  have h : 1 < Real.sqrt 2 := by nlinarith [sq,Real.sqrt_nonneg 2]
  refine ⟨⟨by norm_num,by unfold endpoint;linarith⟩,?_,?_,?_⟩
  · norm_num [D, α, β]
  · norm_num [p,D, α, β]
  · have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    norm_num [Parametric.slope, Real.log_inv]
    field_simp
    <;> ring
    rw [one_div, Real.log_inv]

open Lean in
run_cmd do
  for n in #[``root, ``bounds, ``unique, ``benchmark] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
