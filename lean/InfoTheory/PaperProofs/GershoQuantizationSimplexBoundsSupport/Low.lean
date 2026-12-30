import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cstar

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem integral_lower {w u : ℝ} (hw : 0 < w) (h : w < u) :
    flagj u u ≤ flagJ w u := by
  have hu := hw.trans h
  have cj : ContinuousOn (kernelJ w u) (Icc 0 1) :=
    (kernelJ_cont hw).comp (f := fun v => (u,v)) (by fun_prop) (fun v hv => ⟨hu,hv⟩)
  have b : (∫ _ in (0:ℝ)..1, flagj u u) ≤ ∫ v in (0:ℝ)..1, kernelJ w u v := by
    refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (cj.intervalIntegrable_of_Icc zero_le_one) ?_
    intro v hv
    have hb := blend_pos hw hu hv
    have ht : blend w u v ≤ u := by
      unfold blend
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h.le) (sq_nonneg v))
    unfold kernelJ flagj
    gcongr
  simpa [flagJ,kernelJ,blend] using b

set_option maxHeartbeats 700000 in
theorem low_identity {r s c : ℝ} (hr : 0 < r) (hs : r < s) (hc : 0 < c)
    (hu : c^2 = 3*s^2/4) :
    unsignedU r c 1 + (radial r c - radial s c)/(2*(r^2-s^2)) =
      radial r c * (3*c/(4*s^2*(s+c)) +
        c*(s-r)*(r+2*s-c)/(4*s^2*(s+c)*(r+c)*(r+s))) := by
  have ht := hr.trans hs
  have hn : r^2-s^2 ≠ 0 := by nlinarith
  have eq : unsignedU r c 1 = radial r c * ((1+c/(r+c))/(2*s^2)) := by
    unfold unsignedU slopeR
    rw [sub_self,zero_mul,zero_add]
    congr 1
    field_simp
    rw [hu]
    ring
  rw [eq]
  unfold radial
  field_simp
  ring

theorem low_bound {w : ℝ} (hw : 0 < w) (h : w < 48/43) :
    0.008 < scalarC w (48/43) := by
  have hu : (0:ℝ) < 48/43 := by norm_num
  have eo := flagJ_ode hw hu
  have el := integral_lower hw h
  have em := positive_mixed hw hu
  have ew : (flagj w (48/43) - flagj (48/43) (48/43))/(2*(w-48/43)) ≤
      deriv (fun x => flagJ x (48/43)) w := by
    rw [div_le_iff_of_neg (by linarith)]
    linarith
  let s := √((48:ℝ)/43)
  let c := √(3*((48:ℝ)/43)/4)
  let r := √w
  have hs : s^2 = 48/43 := sq_sqrt hu.le
  have hr : r^2 = w := sq_sqrt hw.le
  have hc : c^2 = 3*(48/43)/4 := sq_sqrt (by norm_num)
  have sr : r < s := sqrt_lt_sqrt hw.le h
  have rp : 0 < r := sqrt_pos.mpr hw
  have cp : 0 < c := by unfold c; positivity
  have sp := rp.trans sr
  have sh : s ≤ 1.057 := by nlinarith
  have ch : c ≤ 0.915 := by nlinarith
  have cl : 0.914 ≤ c := by nlinarith
  have hnon : 0 ≤ c*(s-r)*(r+2*s-c)/(4*s^2*(s+c)*(r+c)*(r+s)) := by
    have a : 0 < s-r := by linarith
    have b : 0 < r+2*s-c := by nlinarith
    positivity
  have hd := low_identity rp sr cp (by rw [hs,hc])
  rw [hr,hs] at hd
  have lb : 0.3265 ≤ radial r c * (3*c/(4*(48/43)*(s+c))) := by
    unfold radial
    have rh := sr.le.trans sh
    calc
      _ ≤ (2:ℝ)/(1.057*0.915*(1.057+0.915)) * (3*0.914/(4*(48/43)*(1.057+0.915))) := by norm_num
      _ ≤ _ := by gcongr
  rw [hs] at hnon
  have ub : 0.3265 ≤ unsignedU r c 1 + deriv (fun x => flagJ x (48/43)) w := by
    change (radial r c - radial s c)/(2*(w-48/43)) ≤ _ at ew
    apply le_trans _ (add_le_add (le_refl (unsignedU r c 1)) ew)
    rw [hd]
    exact lb.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnon)
      (by unfold radial; positivity))
  have ht : 0.98256 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  have mul := mul_le_mul_of_nonneg_left ub (show 0 ≤ simplexTau by linarith)
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr h) em
  unfold scalarC
  rw [H_W hw hu, F_deriv hw hu, (smallU hw hu).deriv]
  unfold r c at mul
  linarith

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
