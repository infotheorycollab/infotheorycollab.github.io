import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Parametric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

def z (t : ℝ) := (t-1)/(2*t)
def w (t : ℝ) := (t^2-1)/(t^2+1)
def dist (t : ℝ) := z t * w t
def opt (t : ℝ) := z t + dist t

lemma sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma ends : 1 < endpoint ∧ 0 < threshold ∧ threshold < 1/4 := by
  unfold endpoint threshold
  have h := Real.sqrt_nonneg 2
  constructor
  · nlinarith [sq]
  constructor <;> nlinarith [sq]

lemma D_eq {t : ℝ} (h : 1 < t) : D t = dist t := by
  have ht : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  have hb : 0 < t^2-1 := by nlinarith
  have ha : 0 < α t := by unfold α; positivity
  have hh : 0 < β t := half_pos hb
  unfold D dist z w
  rw [div_eq_iff (by positivity)]
  unfold α β
  field_simp
  ring

lemma p_eq {t : ℝ} (h : 1 < t) : p t = opt t := by
  have ht : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  unfold p
  rw [D_eq h]
  unfold opt dist z w α
  field_simp
  ring

lemma z_der {t : ℝ} (h : 0 < t) : HasDerivAt z (1/(2*t^2)) t := by
  convert ((hasDerivAt_id' t).sub_const 1).div ((hasDerivAt_id' t).const_mul 2)
    (by dsimp; positivity) using 1 <;> try rfl
  field_simp; ring

lemma w_der {t : ℝ} (h : 0 < t) : HasDerivAt w (4*t/(t^2+1)^2) t := by
  have a := (hasDerivAt_id' t).pow 2
  convert (a.sub_const 1).div (a.add_const 1) (by simp; positivity) using 1 <;> try rfl
  simp; ring

def speed (t : ℝ) := 1/(2*t^2) * w t + z t * (4*t/(t^2+1)^2)

lemma dist_der {t : ℝ} (h : 0 < t) : HasDerivAt dist (speed t) t :=
  (z_der h).mul (w_der h)

lemma speed_pos {t : ℝ} (h : 1 < t) : 0 < speed t := by
  have ht : 0 < t := by linarith
  have hp : 0 < t-1 := by linarith
  have hb : 0 < t^2-1 := by nlinarith
  unfold speed z w
  positivity

lemma dist_one : dist 1 = 0 := by norm_num [dist,z]
lemma dist_end : dist endpoint = threshold := by
  have h := ends.1
  unfold dist z w
  have hp : 0 < endpoint := by linarith
  field_simp
  unfold endpoint threshold
  ring_nf
  grind [sq]

theorem dist_strict : StrictMonoOn dist (Icc 1 endpoint) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact fun t ht => (dist_der (by linarith [ht.1] : 0 < t)).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro t ht
    rw [(dist_der (by linarith [ht.1] : 0 < t)).deriv]
    exact speed_pos ht.1

theorem D_strict : StrictMonoOn D (Ioo 1 endpoint) := by
  intro a ha b hb h
  rw [D_eq ha.1,D_eq hb.1]
  exact dist_strict (Ioo_subset_Icc_self ha) (Ioo_subset_Icc_self hb) h

theorem D_maps : MapsTo D (Ioo 1 endpoint) (Ioo 0 threshold) := by
  intro t ht
  rw [D_eq ht.1,← dist_one,← dist_end]
  exact ⟨dist_strict (left_mem_Icc.mpr ends.1.le) (Ioo_subset_Icc_self ht) ht.1,
    dist_strict (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr ends.1.le) ht.2⟩

lemma dist_surj : SurjOn dist (Icc 1 endpoint) (Icc 0 threshold) := by
  rw [← dist_one, ← dist_end]
  exact intermediate_value_Icc ends.1.le fun t ht =>
    (dist_der (by linarith [ht.1] : 0 < t)).continuousAt.continuousWithinAt

theorem D_surj : SurjOn D (Ioo 1 endpoint) (Ioo 0 threshold) := by
  intro d hd
  obtain ⟨t,ht,rfl⟩ := dist_surj (Ioo_subset_Icc_self hd)
  have h : 1 < t := ht.1.lt_of_ne fun e => by rw [← e,dist_one] at hd;exact lt_irrefl _ hd.1
  refine ⟨t,⟨h,ht.2.lt_of_ne ?_⟩,D_eq h⟩
  intro e
  rw [e,dist_end] at hd
  exact lt_irrefl _ hd.2


def param := Function.invFunOn dist (Icc 1 endpoint)
lemma param_mem {d : ℝ} (h : d ∈ Icc 0 threshold) : param d ∈ Icc 1 endpoint :=
  dist_surj.mapsTo_invFunOn h

lemma param_right {d : ℝ} (h : d ∈ Icc 0 threshold) : dist (param d) = d :=
  dist_surj.rightInvOn_invFunOn h

lemma param_left {t : ℝ} (h : t ∈ Icc 1 endpoint) : param (dist t) = t :=
  dist_strict.injOn.leftInvOn_invFunOn h

lemma param_cont : ContinuousOn param (Icc 0 threshold) := by
  rw [continuousOn_iff_isClosed]
  intro a ha
  refine ⟨dist '' (Icc 1 endpoint ∩ a), ?_, ?_⟩
  · refine ((isCompact_Icc.inter_right ha).image_of_continuousOn ?_).isClosed
    intro t ht
    exact (dist_der (by linarith [ht.1.1] : 0 < t)).continuousAt.continuousWithinAt
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨⟨param x,⟨param_mem hy,hx⟩,param_right hy⟩,hy⟩
  · rintro ⟨⟨t,⟨ht,ha⟩,rfl⟩,hy⟩
    exact ⟨show param (dist t) ∈ a by rwa [param_left ht],hy⟩

lemma param_D {t : ℝ} (h : t ∈ Ioo 1 endpoint) : param (D t) = t :=
  (congrArg param (D_eq h.1)).trans (param_left (Ioo_subset_Icc_self h))

lemma param_der {t : ℝ} (h : t ∈ Ioo 1 endpoint) :
    HasDerivAt param (speed t)⁻¹ (D t) := by
  have hd := D_maps h
  have hn := Icc_mem_nhds hd.1 hd.2
  apply HasDerivAt.of_local_left_inverse (f := dist) (param_cont.continuousAt hn)
  · rw [param_D h]
    exact dist_der (by linarith [h.1])
  · exact (speed_pos h.1).ne'
  · filter_upwards [hn] with x hx using param_right hx

open Lean in
run_cmd do
  for n in #[``D_strict, ``D_maps, ``D_surj, ``param_cont, ``param_der] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
