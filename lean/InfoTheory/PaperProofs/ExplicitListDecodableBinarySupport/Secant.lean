import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BZ

/-! The entropy chord gives an integrable triangle directly, including
the singular endpoint of the entropy derivative. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

lemma chord {q t : ℝ} (hq : q ∈ Ioc (0:ℝ) (1/2)) (ht : t ∈ Icc 0 q) :
    t/q * h q ≤ h t := by
  have hb : t/q ≤ 1 := (div_le_one hq.1).mpr ht.2
  have ha := strictConcave_binEntropy.concaveOn.2
    (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1.le,by linarith [hq.2]⟩)
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by simp) (div_nonneg ht.1 hq.1.le)
    (sub_nonneg.mpr hb) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero,div_mul_cancel₀ _ hq.1.ne',
    binEntropy_zero] at ha
  unfold h
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ha ln2.le

variable {R : ℝ}

lemma u_log_bound (hR : R ∈ Ioo (0:ℝ) 1) :
    u R * (log (2/(1-R)) + 1/2) ≤ (1-R)*log 2 := by
  have hu := u_maps hR
  have he : h (u R) = 1-R := by
    have hx := c_u (Ioo_subset_Icc_self hR); unfold c at hx;linarith
  have ha := chord (show (1:ℝ)/2 ∈ Ioc (0:ℝ) (1/2) by norm_num)
    (Ioo_subset_Icc_self hu)
  rw [h_half,he,mul_one] at ha
  have hb : 2/(1-R) ≤ 1/u R :=
    (div_le_div_iff₀ (sub_pos.mpr hR.2) hu.1).mpr (by linarith)
  have hl := log_le_log (div_pos (by norm_num) (sub_pos.mpr hR.2)) hb
  have hn := (near_zero (Ioo_subset_Ioc_self hu)).1
  rw [he,div_mul_eq_mul_div,div_le_iff₀ ln2] at hn
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hl _) hu.1.le).trans hn

lemma triangle_bound (hR : R ∈ Ioo (0:ℝ) 1) : P R ≤ u R*(1-R)/(2*R) := by
  let q := u R
  have hu : q ∈ Ioo (0:ℝ) (1/2) := u_maps hR
  have hu' := Ioo_subset_Icc_self hu
  have hq : c q = R := c_u (Ioo_subset_Icc_self hR)
  have hc (t) (ht : t ∈ Icc 0 q) : R ≤ c t := by
    rw [← hq]
    exact c_strict.antitoneOn ⟨ht.1,ht.2.trans hu'.2⟩ hu' ht.2
  have hi : ContinuousOn (fun t => 1-R/c t) (Icc 0 q) :=
    continuousOn_const.sub (continuousOn_const.div c_cont.continuousOn
      (fun t ht => (hR.1.trans_le (hc t ht)).ne'))
  let g (t : ℝ) := (1-R)/R*(1-t/q)
  have hg : Continuous g := by unfold g;fun_prop
  have him := hg.intervalIntegrable (μ:=volume) 0 q
  refine (intervalIntegral.integral_mono_on hu.1.le
    (hi.intervalIntegrable_of_Icc hu.1.le) him ?_).trans ?_
  · intro t ht
    have hct := hc t ht
    have hct' := hR.1.trans_le hct
    have hb := chord (Ioo_subset_Ioc_self hu) ht
    unfold c at hq
    rw [show h q = 1-R by linarith] at hb
    rw [show 1-R/c t = (c t-R)/c t by field_simp]
    refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hct) hR.1 hct).trans ?_
    unfold g; rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by unfold c;linarith) hR.1.le
  · have hd (t : ℝ) (_ : t ∈ uIcc 0 q) :
        HasDerivAt (fun x => (1-R)/R*(x-x^2/(2*q))) (g t) t := by
      have h := hasDerivAt_id' t
      convert (h.sub ((h.pow 2).div_const (2*q))).const_mul ((1-R)/R) using 1 <;>
        simp [g] <;> ring_nf <;> simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · change _ ≤ q*(1-R)/(2*R)
      exact le_of_eq (by field_simp [hu.1.ne',hR.1.ne'];ring)
    · exact him

theorem low_radius (hR : R ∈ Ioo (0:ℝ) 1) :
    P R * (2*R*(log (2/(1-R))+1/2)) ≤ log 2*(1-R)^2 := by
  have hd := sub_pos.mpr hR.2
  have hl := log_pos (show 1 < 2/(1-R) from (one_lt_div hd).mpr (by linarith [hR.1]))
  have hi := (le_div_iff₀ (mul_pos (by norm_num) hR.1)).mp (triangle_bound hR)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ log (2/(1-R))+1/2)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (u_log_bound hR) hd.le]

open Lean in
run_cmd do
  for n in #[``chord, ``u_log_bound, ``triangle_bound, ``low_radius] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
