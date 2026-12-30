module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Tests

/-! Alternating Taylor bounds through degrees six and seven. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set
variable {x : ℝ}

theorem increasing_zero {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (he : f 0 = 0)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(hd t).deriv]
    exact hg t (interior_subset ht)
  exact he ▸ hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

def c4 (z : ℝ) := 1-z/2+z^2/24
def c6 (z : ℝ) := c4 z-z^3/720
def s4 (z : ℝ) := 1-z/6+z^2/120
def s6 (z : ℝ) := s4 z-z^3/5040

theorem cos_upper (hx : 0 ≤ x) : cos x ≤ c4 (x^2) := by
  have hd (t : ℝ) : HasDerivAt (fun y => c4 (y^2)-cos y) (sin t-(t-t^3/6)) t := by
    have hi := hasDerivAt_id' t
    have h₂ := hi.pow 2
    convert ((((h₂.div_const 2).const_sub 1).add ((h₂.pow 2).div_const 24)).sub
      (hasDerivAt_cos t)) using 1
    · rfl
    simp only [Pi.pow_apply]
    ring
  have hh := increasing_zero hd (by simp [c4])
    (fun _ ht => sub_nonneg.mpr (sin_ge_sub_cube ht)) hx
  exact sub_nonneg.mp hh

theorem sin_upper (hx : 0 ≤ x) : sin x ≤ x*s4 (x^2) := by
  have hd (t : ℝ) : HasDerivAt (fun y => y*s4 (y^2)-sin y) (c4 (t^2)-cos t) t := by
    have hi := hasDerivAt_id' t
    have h₂ := hi.pow 2
    convert (hi.mul (((h₂.div_const 6).const_sub 1).add ((h₂.pow 2).div_const 120))).sub
      (hasDerivAt_sin t) using 1
    · rfl
    simp only [Pi.pow_apply,Pi.add_apply,c4]
    ring
  have hh := increasing_zero hd (by simp)
    (fun _ ht => sub_nonneg.mpr (cos_upper ht)) hx
  exact sub_nonneg.mp hh

theorem cos_lower6 (hx : 0 ≤ x) : c6 (x^2) ≤ cos x := by
  have hd (t : ℝ) : HasDerivAt (fun y => cos y-c6 (y^2)) (t*s4 (t^2)-sin t) t := by
    have hi := hasDerivAt_id' t
    have h₂ := hi.pow 2
    convert (hasDerivAt_cos t).sub ((((h₂.div_const 2).const_sub 1).add
      ((h₂.pow 2).div_const 24)).sub ((h₂.pow 3).div_const 720)) using 1
    · rfl
    simp only [Pi.pow_apply,s4]
    ring
  have hh := increasing_zero hd (by simp [c6,c4])
    (fun _ ht => sub_nonneg.mpr (sin_upper ht)) hx
  exact sub_nonneg.mp hh

theorem sin_lower7 (hx : 0 ≤ x) : x*s6 (x^2) ≤ sin x := by
  have hd (t : ℝ) : HasDerivAt (fun y => sin y-y*s6 (y^2)) (cos t-c6 (t^2)) t := by
    have hi := hasDerivAt_id' t
    have h₂ := hi.pow 2
    convert (hasDerivAt_sin t).sub (hi.mul ((((h₂.div_const 6).const_sub 1).add
      ((h₂.pow 2).div_const 120)).sub ((h₂.pow 3).div_const 5040))) using 1
    · rfl
    simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,c6,c4]
    ring
  have hh := increasing_zero hd (by simp)
    (fun _ ht => sub_nonneg.mpr (cos_lower6 ht)) hx
  exact sub_nonneg.mp hh

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
