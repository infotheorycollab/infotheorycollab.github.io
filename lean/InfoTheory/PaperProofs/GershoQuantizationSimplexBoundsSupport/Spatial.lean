import InfoTheory.PaperProofs.GershoQuantizationSimplexBoundsSupport.Facet

namespace InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
open Real

/-- Coefficient of the 3D radial vector field. On a ray it transports precisely
the charge radialP through each sphere of positive radius. -/
noncomputable def fieldCoeff (w : ℝ) := w/5-1/3+(2/15)*simplexTau/(√w)^3

theorem sphere_charge {r : ℝ} (hr : 0 < r) :
    r^3*fieldCoeff (r^2) = radialP r := by
  unfold fieldCoeff radialP
  rw [sqrt_sq hr.le]
  field_simp

theorem boundary_sign {r : ℝ} (hr : 7/6 ≤ r) :
    0 < r*fieldCoeff (r^2) := by
  have hp : 0 < r := by linarith
  have h := (radial_tail hr).1.trans_lt (radial_tail hr).2
  rw [← sphere_charge hp] at h
  exact mul_pos hp (pos_of_mul_pos_right h (by positivity))

theorem fieldCoeff_deriv {w : ℝ} (hw : 0 < w) :
    HasDerivAt fieldCoeff (1/5 - simplexTau/(5*(√w)^5)) w := by
  have d := ((hasDerivAt_id' w).sqrt hw.ne').pow 3
  have k := ((((hasDerivAt_id' w).div_const 5).sub_const (1/3)).add
    ((hasDerivAt_const w ((2/15)*simplexTau)).div d (by change (√w)^3 ≠ 0; positivity)))
  convert k using 1
  · rfl
  · simp only [Pi.pow_apply]
    norm_num
    field_simp
    <;> ring

noncomputable def spaceComponent (y z x : ℝ) := x*fieldCoeff (x^2+y^2+z^2)

theorem space_partial {x y z : ℝ} (h : 0 < x^2+y^2+z^2) :
    deriv (spaceComponent y z) x =
      fieldCoeff (x^2+y^2+z^2)+2*x^2*(1/5-simplexTau/(5*(√(x^2+y^2+z^2))^5)) := by
  have d : HasDerivAt (fun t => t^2+y^2+z^2) (2*x) x := by
    convert ((((hasDerivAt_id' x).pow 2).add_const (y^2)).add_const (z^2)) using 1
    <;> norm_num
  have k := ((hasDerivAt_id' x).mul ((fieldCoeff_deriv h).comp x d)).deriv
  change deriv (spaceComponent y z) x =
    1*fieldCoeff (x^2+y^2+z^2)+x*((1/5-simplexTau/(5*(√(x^2+y^2+z^2))^5))*(2*x)) at k
  rw [k]
  ring

theorem field_balance {w : ℝ} (hw : 0 < w) :
    3*fieldCoeff w + 2*w*(1/5-simplexTau/(5*(√w)^5)) = w-1 := by
  unfold fieldCoeff
  have h : (√w)^5 = (√w)^3*w := by
    rw [show (5:ℕ) = 3+2 by decide,pow_add,sq_sqrt hw.le]
  rw [h]
  field_simp
  ring

theorem space_divergence {x y z : ℝ} (h : 0 < x^2+y^2+z^2) :
    deriv (spaceComponent y z) x + deriv (spaceComponent z x) y +
      deriv (spaceComponent x y) z = x^2+y^2+z^2-1 := by
  rw [space_partial h, space_partial (x := y) (y := z) (z := x) (by linarith),
    space_partial (x := z) (y := x) (z := y) (by linarith),
    show y^2+z^2+x^2=x^2+y^2+z^2 by ring,
    show z^2+x^2+y^2=x^2+y^2+z^2 by ring]
  linear_combination field_balance h

theorem facet_transport {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    deriv (facetComponent h y) x + deriv (facetComponent h x) y =
      h * fieldCoeff (h^2+x^2+y^2) := by
  rw [facet_divergence hh]
  unfold fieldCoeff
  ring

end InfoTheory.PaperProofs.GershoQuantizationSimplexBounds
