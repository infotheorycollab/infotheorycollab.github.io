import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Cstar

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real MeasureTheory Set

noncomputable def radialP (r : ℝ) := r^5/5 - r^3/3 + (2/15)*simplexTau

theorem radialP_deriv (r : ℝ) : HasDerivAt radialP (r^2*(r^2-1)) r := by
  have id := hasDerivAt_id' r
  convert ((((id.pow 5).div_const 5).sub ((id.pow 3).div_const 3)).add_const
    ((2/15)*simplexTau)) using 1
  · rfl
  · ring

theorem radialP_flux {r : ℝ} (hr : 0 < r) :
    radialP r = 2/15*r^3 * flux (r^2) (r^2) := by
  unfold radialP flux
  rw [sqrt_sq hr.le]
  field_simp
  ring

theorem radial_tail {r : ℝ} (hr : 7/6 ≤ r) :
    0 ≤ (∫ t in (7/6:ℝ)..r, t^2*(t^2-1)) ∧
    (∫ t in (7/6:ℝ)..r, t^2*(t^2-1)) < radialP r := by
  have pos : 0 < radialP (7/6) := by
    rw [radialP_flux (by norm_num),show ((7:ℝ)/6)^2=49/36 by norm_num]
    have h := cutoff_strict (h := 7/6) (by norm_num)
    rw [show ((7:ℝ)/6)^2=49/36 by norm_num] at h
    exact mul_pos (by norm_num) (lt_trans (by norm_num) h)
  constructor
  · apply intervalIntegral.integral_nonneg hr
    intro t ht
    exact mul_nonneg (sq_nonneg _) (by nlinarith [ht.1])
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := radialP) (fun t _ => radialP_deriv t)
      ((show Continuous (fun t : ℝ => t^2*(t^2-1)) by fun_prop).intervalIntegrable _ _)]
    exact sub_lt_self _ pos

theorem flux_w {w l : ℝ} (hw : 0 < w) (hl : 0 < l) :
    HasDerivAt (fun x => flux x l)
      (3/4 - simplexTau*radial (√w) (√l)*slopeR (√w) (√l)) w := by
  have d := smallW hw (u := 4*l/3) (by positivity)
  have k := ((((hasDerivAt_id' w).add_const l).const_mul (3/4)).sub_const
    (5/2)).add (d.const_mul simplexTau)
  convert k using 1
  · funext x
    simp only [Pi.add_apply,flux,flagj,show 3*(4*l/3)/4=l by ring]
    ring
  · simp only [flagj,radial,show 3*(4*l/3)/4=l by ring]
    ring

theorem flux_slope {w l : ℝ} (hw : 0 < w) (hl : 0 < l) :
    flux w l + (w-l)*deriv (fun y => flux y l) w = 3/2*w-5/2 + simplexTau/(√w)^3 := by
  rw [(flux_w hw hl).deriv]
  have he : radial (√w) (√l)*(1-(w-l)*slopeR (√w) (√l)) = 1/(√w)^3 := by
    generalize hr : √w = r
    generalize hs : √l = s
    have hp : 0 < r := hr ▸ (sqrt_pos.mpr hw)
    have hq : 0 < s := hs ▸ (sqrt_pos.mpr hl)
    rw [show w = r^2 by rw [← hr,sq_sqrt hw.le],show l = s^2 by rw [← hs,sq_sqrt hl.le]]
    unfold radial slopeR
    field_simp
    ring
  unfold flux radial
  unfold radial at he
  simp only [div_eq_mul_inv] at he ⊢
  linear_combination simplexTau*he

noncomputable def facetComponent (h y x : ℝ) :=
  (1/15)*h*x * flux (h^2+x^2+y^2) (h^2)

theorem facet_partial {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    deriv (facetComponent h y) x =
      h/15 * (flux (h^2+x^2+y^2) (h^2) +
        2*x^2*deriv (fun t => flux t (h^2)) (h^2+x^2+y^2)) := by
  have h₁ : HasDerivAt (fun t : ℝ => h^2+t^2+y^2) (2*x) x := by
    convert ((((hasDerivAt_id' x).pow 2).const_add (h^2)).add_const (y^2)) using 1
    <;> norm_num
  have h₂ := (flux_w (w := h^2+x^2+y^2) (by positivity)
    (sq_pos_of_pos hh)).differentiableAt.hasDerivAt
  have e := (((hasDerivAt_id' x).const_mul ((1/15)*h)).mul (h₂.comp x h₁)).deriv
  change deriv (facetComponent h y) x = _ at e
  rw [e]
  simp only [Function.comp_apply]
  ring

/-- Planar divergence on a facet, expressed as the sum of the two partial derivatives. -/
theorem facet_divergence {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    deriv (facetComponent h y) x + deriv (facetComponent h x) y =
      2/15*h*(3/2*(h^2+x^2+y^2)-5/2 + simplexTau/(√(h^2+x^2+y^2))^3) := by
  rw [facet_partial hh,facet_partial hh,show h^2+y^2+x^2=h^2+x^2+y^2 by ring]
  linear_combination 2/15*h * flux_slope (w := h^2+x^2+y^2) (by positivity) (sq_pos_of_pos hh)

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
