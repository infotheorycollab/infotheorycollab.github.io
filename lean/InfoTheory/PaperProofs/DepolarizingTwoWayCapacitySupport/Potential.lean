import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Projection
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace Carleman
open MeasureTheory Metric
open scoped ComplexConjugate

variable {a x r d : ℝ} {w u : ℂ}

theorem avg_pole (hr : |r| < 1) (hw : 1 ≤ ‖w‖) :
    avg r (fun z => log ‖z-w‖) = log ‖(r:ℂ)-w‖ := by
  rcases hw.eq_or_lt with h|h
  · exact avg_boundary hr h.symm
  exact avg_outside hr h

theorem product_potential (hr : |r| < 1) (hd : 0 < d) (hw : 1 ≤ ‖w‖) (hu : 1 ≤ ‖u‖)
    (he : ∀ z : ℂ, ‖z‖ = 1 → |x-coord a z| = d*‖z-w‖*‖z-u‖) :
    Integrable (pot a x) circleLaw ∧
      avg r (pot a x) = log (d*‖(r:ℂ)-w‖*‖(r:ℂ)-u‖) := by
  let f := fun z : ℂ => log d + log ‖z-w‖ + log ‖z-u‖
  have hf : pot a x =ᵐ[circleLaw] f := by
    filter_upwards [circle_mem,circle_avoid w,circle_avoid u] with z hz hw' hu'
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hw')
    have hm := norm_pos_iff.mpr (sub_ne_zero.mpr hu')
    unfold pot f
    rw [he z (by simpa [mem_sphere] using hz),Real.log_mul (by positivity) hm.ne',
      Real.log_mul hd.ne' hn.ne']
  have hi := (integrable_const (μ := circleLaw) (log d)).add (log_integrable w)
  refine ⟨(hi.add (log_integrable u)).congr hf.symm,?_⟩
  have ha : avg r (pot a x) = avg r f := by
    apply integral_congr_ae
    exact hf.mono fun z hz => congrArg (P r z * ·) hz
  have hn : 0 < ‖(r:ℂ)-w‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_apply_ne norm (by simpa using (hr.trans_le hw).ne)))
  have hm : 0 < ‖(r:ℂ)-u‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_apply_ne norm (by simpa using (hr.trans_le hu).ne)))
  rw [ha]
  unfold f
  change Integrable (fun z : ℂ => log d + log ‖z-w‖) circleLaw at hi
  rw [avg_add hr hi (log_integrable u),avg_add hr (integrable_const _) (log_integrable w),
    avg_const hr,avg_pole hr hw,avg_pole hr hu,Real.log_mul (by positivity) hm.ne',
    Real.log_mul hd.ne' hn.ne']

theorem real_distance {v : ℝ} (hw : ‖w‖ = 1) :
    ‖(v:ℂ)-w‖^2 = v^2-2*v*w.re+1 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im]
  linarith only [norm_parts hw]

theorem interior_potential {v : ℝ} (ha : 1 < a) (hv : 0 < v)
    (hx : x ∈ Set.Icc (1:ℝ) (a^2)) :
    Integrable (pot a x) circleLaw ∧
      avg (pole v) (pot a x) = log (((x-1)*v^2+(a^2-x))/(1+v)^2) := by
  obtain ⟨w,hw,rfl⟩ := coord_preimage ha hx
  have h₁ : ‖conj w‖ = 1 := by simpa using hw
  obtain ⟨hi,he⟩ := product_potential (pole_lt hv) (by nlinarith : 0 < (a^2-1)/4)
    hw.ge h₁.ge (fun z hz => projected_distance ha hz hw)
  refine ⟨hi,he.trans (congrArg log ?_)⟩
  have h : ‖(pole v:ℂ)-conj w‖ = ‖(pole v:ℂ)-w‖ := by
    rw [← Complex.norm_conj ((pole v:ℂ)-conj w)]
    simp
  rw [h,mul_assoc,← sq,real_distance hw]
  unfold pole coord
  field_simp
  <;> ring

end Carleman

open Lean in
run_cmd do
  for n in #[``Carleman.avg_pole, ``Carleman.product_potential, ``Carleman.real_distance, ``Carleman.interior_potential] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
