import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.ZbCurveDifferential

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
open Set Filter Topology Parametric

lemma slice_der {x d : ℝ} (hd : 0 < d) (hl : 2*d < x) (hu : x ≤ 1/2) :
    deriv (fun y => rate y d) x = dx x d := by
  have h := rate_der hd hl hu (hasDerivAt_id' x) (hasDerivAt_const x d) rfl rfl
  simpa using h.deriv

lemma slice_cont (d : ℝ) : Continuous (fun y => rate y d) :=
  continuous_iff_continuousAt.mpr fun _ => cont_rate continuousAt_id continuousAt_const

lemma decrease {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    StrictAntiOn (fun y => rate y (D t)) (Icc (2*D t) (p t)) := by
  have hd := (D_maps ht).1
  have hp := bounds ht
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (slice_cont _).continuousOn
  rw [interior_Icc]
  intro x hx
  have hu := hx.2.trans hp.2
  have hs := cubic_strict hd (show x ∈ Icc (2*D t) (1/2) from ⟨hx.1.le,hu.le⟩)
    (Ioo_subset_Icc_self hp) hx.2
  rw [root ht] at hs
  have hn : 0 < num x (D t) := by
    unfold num
    exact mul_pos (mul_pos (by linarith [hx.1]) (sub_pos.mpr hx.1))
      (pow_pos (by linarith) _)
  rw [slice_der hd hx.1 hu.le,dx]
  have h : num x (D t) < den x (D t) := sub_neg.mp (by
    rw [diff]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hs)
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.log_lt_log hn h)) (Real.log_pos (by norm_num))

lemma increase {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    StrictMonoOn (fun y => rate y (D t)) (Icc (p t) (1/2)) := by
  have hd := (D_maps ht).1
  have hp := bounds ht
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (slice_cont _).continuousOn
  rw [interior_Icc]
  intro x hx
  have hl := hp.1.trans hx.1
  have hs := cubic_strict hd (Ioo_subset_Icc_self hp)
    (show x ∈ Icc (2*D t) (1/2) from ⟨hl.le,hx.2.le⟩) hx.1
  rw [root ht] at hs
  have hn : 0 < den x (D t) := by
    unfold den
    exact mul_pos (pow_pos (by linarith [hx.2]) _) (pow_pos (by linarith) _)
  rw [slice_der hd hl hx.2.le,dx]
  have h : den x (D t) < num x (D t) := sub_pos.mp (by
    rw [diff]; exact mul_pos_of_neg_of_neg (neg_neg_of_pos hd) hs)
  exact div_pos (sub_pos.mpr (Real.log_lt_log hn h)) (Real.log_pos (by norm_num))

theorem minimum {t : ℝ} (ht : t ∈ Ioo 1 endpoint) {x : ℝ}
    (hx : x ∈ Icc (2*D t) (1/2)) : rate (p t) (D t) ≤ rate x (D t) := by
  rcases le_total x (p t) with h|h
  · exact (decrease ht).antitoneOn ⟨hx.1,h⟩ (right_mem_Icc.mpr (bounds ht).1.le) h
  · exact (increase ht).monotoneOn (left_mem_Icc.mpr (bounds ht).2.le) ⟨h,hx.2⟩ h

theorem separation {t : ℝ} (ht : t ∈ Ioo 1 endpoint) :
    rate (p t) (D t) < rate (1/2) (D t) :=
  increase ht (left_mem_Icc.mpr (bounds ht).2.le) (right_mem_Icc.mpr (bounds ht).2.le)
    (bounds ht).2

open Lean in
run_cmd do
  for n in #[``minimum, ``separation] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.ZbCurve
end
