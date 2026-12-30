import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Kernel
import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Integral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real Filter MeasureTheory Set
open scoped Topology

theorem interval_deriv {F D : ℝ → ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hc : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Icc 0 1))
    (hd : ContinuousOn (Function.uncurry D) (Ioi 0 ×ˢ Icc 0 1))
    (diff : ∀ x : ℝ, 0 < x → ∀ v ∈ Icc (0:ℝ) 1, HasDerivAt (fun y => F y v) (D x v) x) :
    HasDerivAt (fun y => ∫ v in (0:ℝ)..1, F y v) (∫ v in (0:ℝ)..1, D u v) u := by
  have ci (G : ℝ → ℝ → ℝ) (hg : ContinuousOn (Function.uncurry G) (Ioi 0 ×ˢ Icc 0 1))
      (x : ℝ) (hx : 0 < x) : IntervalIntegrable (G x) volume 0 1 :=
    (show ContinuousOn (G x) (Icc 0 1) from
      hg.comp (f := fun v => (x,v)) (by fun_prop) (fun v hv => ⟨hx,hv⟩)).intervalIntegrable_of_Icc
        zero_le_one
  let S := Icc (u/2) (2*u)
  have hs : S ∈ 𝓝 u := Icc_mem_nhds (by linarith) (by linarith)
  have pos : ∀ x ∈ S, 0 < x := fun x hx => lt_of_lt_of_le (half_pos hu) hx.1
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hd.mono (show S ×ˢ Icc 0 1 ⊆ Ioi 0 ×ˢ Icc 0 1 from fun z hz => ⟨pos _ hz.1,hz.2⟩))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := D) (bound := fun _ => M) hs ?_ (ci F hc _ hu) ?_
    ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with x hx
    exact (intervalIntegrable_iff.mp (ci F hc x (pos _ hx))).aestronglyMeasurable
  · exact (intervalIntegrable_iff.mp (ci D hd u hu)).aestronglyMeasurable
  · exact Eventually.of_forall fun v hv x hx => hM (x,v)
      ⟨hx,by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hv⟩
  · exact Eventually.of_forall fun v hv x hx => diff x (pos _ hx) v
      (by simpa [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hv)

noncomputable def blend (w u v : ℝ) := u + (w-u)*v^2
noncomputable def kernelJ (w u v : ℝ) := flagj (blend w u v) u
noncomputable def kernelU (w u v : ℝ) :=
  -unsignedU (√(blend w u v)) (√(3*u/4)) (v^2)

theorem blend_pos {w u v : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1) :
    0 < blend w u v := by
  have h : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  unfold blend
  rcases le_total u w with h'|h'
  · exact add_pos_of_pos_of_nonneg hu (mul_nonneg (sub_nonneg.mpr h') (sq_nonneg _))
  · nlinarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h)]

theorem kernelJ_cont {w : ℝ} (hw : 0 < w) :
    ContinuousOn (Function.uncurry (kernelJ w)) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold Function.uncurry kernelJ flagj
  apply ContinuousOn.div (g := fun z : ℝ × ℝ => √(blend w z.1 z.2)*√(3*z.1/4)*
    (√(blend w z.1 z.2)+√(3*z.1/4)))
  · fun_prop
  · unfold blend
    fun_prop
  · intro z hz
    have h := blend_pos hw hz.1 hz.2
    have hu : 0 < z.1 := hz.1
    positivity

theorem kernelU_cont {w : ℝ} (hw : 0 < w) :
    ContinuousOn (Function.uncurry (kernelU w)) (Ioi 0 ×ˢ Icc 0 1) := by
  unfold Function.uncurry kernelU unsignedU radial slopeR blend
  fun_prop (disch :=
    intro z hz
    have h := blend_pos hw hz.1 hz.2
    unfold blend at h
    have hu : 0 < z.1 := hz.1
    positivity)

theorem kernelJ_deriv {w u v : ℝ} (hw : 0 < w) (hu : 0 < u) (hv : v ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun y => kernelJ w y v) (kernelU w u v) u := by
  have h := blend_pos hw hu hv
  apply radial_differential (r := fun y => √(blend w y v)) (c := fun y => √(3*y/4))
    (a := 1-v^2) (b := 3/4) (sqrt_pos.mpr h) (by positivity)
  · refine HasDerivAt.sqrt (f := fun y => blend w y v) ?_ h.ne'
    have hd := hasDerivAt_id' u
    convert hd.add (((hasDerivAt_const u w).sub hd).mul_const (v^2)) using 1
    · rfl
    · ring
  · refine HasDerivAt.sqrt (f := fun y : ℝ => 3*y/4) ?_ (by positivity)
    convert ((hasDerivAt_id' u).const_mul 3).div_const 4 using 1
    <;> norm_num

theorem flagJ_deriv {w u : ℝ} (hw : 0 < w) (hu : 0 < u) :
    HasDerivAt (flagJ w) (∫ v in (0:ℝ)..1, kernelU w u v) u :=
  interval_deriv hu (kernelJ_cont hw) (kernelU_cont hw)
    (fun _ hy _ hv => kernelJ_deriv hw hy hv)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
