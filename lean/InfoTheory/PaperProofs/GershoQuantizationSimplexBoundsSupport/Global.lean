import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Parametric
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cutoff

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set

theorem kernel_support {w W U v : ℝ} (hw : 0 < w) (hW : 0 < W) (hU : 0 < U)
    (hne : w ≠ W) (hv : v ∈ Ioc (0:ℝ) 1) :
    (1-(w-W)*3/(2*W))*kernelJ W U v <
      kernelJ w U v + ((w-W)*U/W)*kernelU w U v := by
  have hr := blend_pos hw hU (Ioc_subset_Icc_self hv)
  have hs := blend_pos hW hU (Ioc_subset_Icc_self hv)
  have hc : 0 < 3*U/4 := by positivity
  unfold kernelU
  rw [mul_neg,← sub_eq_add_neg]
  exact radial_support (sqrt_pos.mpr hr) (sqrt_pos.mpr hs) (sqrt_pos.mpr hc)
    hW hU (sq_pos_of_pos hv.1) (by nlinarith [hv.1,hv.2]) (sq_sqrt hr.le)
    (sq_sqrt hs.le) (sq_sqrt hc.le) hne

theorem J_support {w W U : ℝ} (hw : 0 < w) (hW : 0 < W) (hU : 0 < U) (hne : w ≠ W) :
    (1-(w-W)*3/(2*W))*flagJ W U <
      flagJ w U + ((w-W)*U/W)*deriv (flagJ w) U := by
  have ck (t : ℝ) (ht : 0 < t) : ContinuousOn (kernelJ t U) (Icc 0 1) :=
    (kernelJ_cont ht).comp (f := fun v => (U,v)) (by fun_prop) (fun v hv => ⟨hU,hv⟩)
  have cu : ContinuousOn (kernelU w U) (Icc 0 1) :=
    (kernelU_cont hw).comp (f := fun v => (U,v)) (by fun_prop) (fun v hv => ⟨hU,hv⟩)
  let a := 1-(w-W)*3/(2*W)
  let b := ((w-W)*U/W)
  have cf : ContinuousOn (fun v => a * kernelJ W U v) (Icc 0 1) :=
    continuousOn_const.mul (ck _ hW)
  have cg : ContinuousOn (fun v => b * kernelU w U v) (Icc 0 1) := continuousOn_const.mul cu
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun v => a * kernelJ W U v) (g := fun v => kernelJ w U v + b * kernelU w U v)
    zero_lt_one cf ((ck _ hw).add cg) (fun v hv => (kernel_support hw hW hU hne hv).le)
    ⟨1,⟨zero_le_one,le_rfl⟩,kernel_support hw hW hU hne (right_mem_Ioc.mpr zero_lt_one)⟩
  rw [intervalIntegral.integral_add ((ck _ hw).intervalIntegrable_of_Icc zero_le_one)
    (cg.intervalIntegrable_of_Icc zero_le_one), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  rw [(flagJ_deriv hw hU).deriv]
  exact h

noncomputable def scalarH (w u : ℝ) := w/4 + 17*u/16 - 5/2 + simplexTau * flagJ w u
noncomputable def scalarQ (w t : ℝ) :=
  scalarH w (48/43) + (t-48/43)*deriv (scalarH w) (48/43)

theorem H_deriv {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    deriv (scalarH w) u = 17/16 + simplexTau * deriv (flagJ w) u := by
  have h := flagJ_deriv hw hu
  rw [h.deriv]
  have k := (((((hasDerivAt_id' u).const_mul 17).div_const 16).const_add (w/4)).sub_const
    (5/2)).add (h.const_mul simplexTau)
  rw [mul_one] at k
  exact k.deriv

/-- Lemma (3), strengthened to every positive w without the cutoff. -/
theorem scalar_vertex {w : ℝ} (hw : 0 < w) :
    0 ≤ scalarQ w (8*w/9) ∧ (scalarQ w (8*w/9) = 0 ↔ w = 54/43) := by
  have ht : 0 < simplexTau := by unfold simplexTau; linarith [tau_tight.1]
  have one : simplexTau * flagJ (54/43) (48/43) = 1 := by
    have h : flagJ (54/43) (48/43) ≠ 0 := by
      intro hz
      simp [simplexTau,hz] at ht
    unfold simplexTau
    exact one_div_mul_cancel h
  unfold scalarQ
  rw [H_deriv hw (by norm_num)]
  unfold scalarH
  by_cases e : w = 54/43
  · rw [e,one]
    norm_num
  · have h := mul_lt_mul_of_pos_left
      (J_support hw (by norm_num : (0:ℝ)<54/43) (by norm_num : (0:ℝ)<48/43) e) ht
    rw [← mul_assoc, mul_comm simplexTau, mul_assoc, one] at h
    have hpos : 0 < w/4 + 17*(48/43)/16 - 5/2 + simplexTau * flagJ w (48/43) +
        (8*w/9 - 48/43) * (17/16 + simplexTau * deriv (flagJ w) (48/43)) := by
      linear_combination h
    exact ⟨hpos.le, iff_of_false hpos.ne' e⟩

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
