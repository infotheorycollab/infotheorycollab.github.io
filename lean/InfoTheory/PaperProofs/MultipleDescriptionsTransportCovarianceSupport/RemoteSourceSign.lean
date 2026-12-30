import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.RemoteSourceDerivative
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
open Real Set Filter Topology


variable {r x : ℝ}

lemma gain_zero (r : ℝ) : gain r 0 = 0 := by simp [gain,shift];ring
lemma speed_zero (r : ℝ) : speed r 0 = 0 := by
  have h : 1-(1:ℝ)/2 = 1/2 := by norm_num
  simp only [speed,odds,shift,mul_zero,sub_zero,h,sub_self,zero_div]

theorem mean (hr : r ∈ Icc (0:ℝ) 1) (hx : x ∈ Ioc (0:ℝ) 1) :
    ∃ y ∈ Ioo 0 x, ∃ z ∈ Ioo 0 y, gain r x = curve r z * y * x := by
  have hc : Continuous (gain r) := by unfold gain shift;fun_prop
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (gain r) (speed r) hx.1 hc.continuousOn
    (fun t ht => gain_d hr ⟨ht.1.le,ht.2.trans_le hx.2⟩)
  have ha : ContinuousOn (speed r) (Icc 0 y) := by
    intro t ht
    exact (speed_d hr ⟨ht.1,ht.2.trans_lt (hy.2.trans_le hx.2)⟩).continuousAt.continuousWithinAt
  obtain ⟨z,hz,hv⟩ := exists_hasDerivAt_eq_slope (speed r) (curve r) hy.1 ha
    (fun t ht => speed_d hr ⟨ht.1.le,ht.2.trans (hy.2.trans_le hx.2)⟩)
  rw [gain_zero,sub_zero,sub_zero] at he
  rw [speed_zero,sub_zero,sub_zero] at hv
  exact ⟨y,hy,z,hz,by rw [(eq_div_iff hy.1.ne').mp hv,(eq_div_iff hx.1.ne').mp he]⟩

theorem gain_nonpos (hr : r ∈ Icc (0:ℝ) 1) (h : 2*r^2 ≤ 1) (hx : x ∈ Icc (0:ℝ) 1) :
    gain r x ≤ 0 := by
  obtain he | hp := hx.1.eq_or_lt
  · rw [← he,gain_zero]
  obtain ⟨y,hy,z,hz,e⟩ := mean hr ⟨hp,hx.2⟩
  have hz1 : z < 1 := hz.2.trans (hy.2.trans_le hx.2)
  have ha : 0 < 1-z^2 := by nlinarith [hz.1]
  have hb : 1-z^2 ≤ 1-(r*z)^2 := by
    have hh := mul_le_mul_of_nonneg_right hr.2 hz.1.le
    nlinarith [mul_nonneg hr.1 hz.1.le]
  rw [e]
  apply mul_nonpos_of_nonpos_of_nonneg _ hp.le
  apply mul_nonpos_of_nonpos_of_nonneg _ hy.1.le
  exact sub_nonpos.mpr (div_le_div₀ zero_le_one h ha hb)

theorem gain_pos (hr : r ∈ Icc (0:ℝ) 1) (h : 1 < 2*r^2) :
    ∃ x ∈ Ioo (0:ℝ) 1, 0 < gain r x := by
  have hc : ContinuousAt (curve r) 0 := by unfold curve;fun_prop (disch := norm_num)
  have hv : 0 < curve r 0 := by simpa [curve] using sub_pos.mpr h
  obtain ⟨b,hb,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hc.eventually (lt_mem_nhds hv)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (show 0 < b from hb) zero_lt_one)
  obtain ⟨y,hy,z,hz,e⟩ := mean hr ⟨hx,(lt_min_iff.mp hx').2.le⟩
  have hc' : 0 < curve r z := hs ⟨hz.1,hz.2.trans (hy.2.trans (lt_min_iff.mp hx').1)⟩
  exact ⟨x,⟨hx,(lt_min_iff.mp hx').2⟩,e.symm ▸ mul_pos (mul_pos hc' hy.1) hx⟩

open Lean in
run_cmd do
  for n in #[``mean, ``gain_nonpos, ``gain_pos] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.RemoteSource
end
