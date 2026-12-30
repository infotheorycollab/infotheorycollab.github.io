module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Roots
public import Mathlib.Analysis.Real.Pi.Bounds

/-! A monotone parametrization of the free boundary by the odd angle.
R is the width ratio 2β/b and P = R/v. The crossing becomes Y(b)=F(v). -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set

def arc := Icc (π/2) π
def denom (v : ℝ) := sin v - v*cos v
def P (v : ℝ) := -cos v / denom v
def R (v : ℝ) := v*P v
def F (v : ℝ) := (1-(1-R v)^3)/6 + P v^2/2
def Y (b : ℝ) := (2*b-4)/b^2

variable {v x b α : ℝ}

theorem arc_pos (hv : v ∈ arc) : 0 < v := by linarith [hv.1,pi_pos]

theorem arc_cos (hv : v ∈ Ioo (π/2) π) : cos v < 0 := by
  rw [← cos_pi_div_two]
  exact strictAntiOn_cos ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
    ⟨(arc_pos (Ioo_subset_Icc_self hv)).le,hv.2.le⟩ hv.1

theorem denom_pos (hv : v ∈ arc) : 0 < denom v := by
  have hp := arc_pos hv
  rcases hv.2.eq_or_lt with rfl|hl
  · simp [denom,pi_pos]
  unfold denom
  exact sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hp.le
    (cos_nonpos_of_pi_div_two_le_of_le hv.1 (by linarith [hv.2,pi_pos]))) (sin_pos_of_mem_Ioo ⟨hp,hl⟩))

theorem p_deriv (hv : v ∈ arc) : HasDerivAt P (sin v^2/denom v^2) v := by
  have hd := (denom_pos hv).ne'
  have hi := hasDerivAt_id' v
  have he := (hasDerivAt_sin v).sub (hi.mul (hasDerivAt_cos v))
  convert (hasDerivAt_cos v).neg.div he hd using 1
  · rfl
  unfold denom
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply]
  ring

theorem p_cont : ContinuousOn P arc := fun _ h => (p_deriv h).continuousAt.continuousWithinAt

theorem p_strict : StrictMonoOn P arc := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p_cont
  rw [interior_Icc]
  intro v hv
  have h := Ioo_subset_Icc_self hv
  rw [(p_deriv h).deriv]
  exact div_pos (sq_pos_of_pos (sin_pos_of_mem_Ioo ⟨arc_pos h,hv.2⟩)) (sq_pos_of_pos (denom_pos h))

theorem p_nonneg (hv : v ∈ arc) : 0 ≤ P v :=
  div_nonneg (neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hv.1 (by linarith [hv.2,pi_pos]))) (denom_pos hv).le

theorem p_pos (hv : v ∈ Ioo (π/2) π) : 0 < P v :=
  div_pos (neg_pos.mpr (arc_cos hv)) (denom_pos (Ioo_subset_Icc_self hv))

theorem r_strict : StrictMonoOn R arc := by
  intro x hx y hy hxy
  exact (mul_le_mul_of_nonneg_right hxy.le (p_nonneg hx)).trans_lt
    (mul_lt_mul_of_pos_left (p_strict hx hy hxy) (arc_pos hy))

theorem f_strict : StrictMonoOn F arc := by
  intro x hx y hy hxy
  have hr := r_strict hx hy hxy
  have hp := p_strict hx hy hxy
  have h := pow_le_pow_left₀ (p_nonneg hx) hp.le 2
  have hh := (show Odd 3 by decide).strictMono_pow (show 1-R y < 1-R x by linarith)
  unfold F
  linarith

theorem arc_left : π/2 ∈ arc := ⟨le_rfl,by linarith [pi_pos]⟩
theorem arc_right : π ∈ arc := ⟨by linarith [pi_pos],le_rfl⟩

@[simp] theorem p_left : P (π/2) = 0 := by simp [P]
@[simp] theorem r_left : R (π/2) = 0 := by simp [R]
@[simp] theorem f_left : F (π/2) = 0 := by simp [F]
@[simp] theorem p_right : P π = 1/π := by simp [P,denom]
@[simp] theorem r_right : R π = 1 := by rw [R,p_right];field_simp

theorem f_right : F π < 2/9 := by
  rw [F,r_right,p_right]
  field_simp
  nlinarith [pi_gt_three]

theorem f_bounds (hv : v ∈ arc) : 0 ≤ F v ∧ F v < 2/9 :=
  ⟨f_left ▸ f_strict.monotoneOn arc_left hv hv.1,
    (f_strict.monotoneOn hv arc_right hv.2).trans_lt f_right⟩

theorem r_cont : ContinuousOn R arc := (continuousOn_id' _).mul p_cont
theorem f_cont : ContinuousOn F arc :=
  ((continuousOn_const.sub ((continuousOn_const.sub r_cont).pow 3)).div_const 6).add
    ((p_cont.pow 2).div_const 2)

theorem y_strict : StrictMonoOn Y (Icc 2 4) := by
  intro a ha b hb hab
  have ha' : 0 < a := by linarith [ha.1]
  have hb' : 0 < b := by linarith
  have h : 0 < 2*a+2*b-a*b := by
    have he : 0 < 4-a := by linarith [hb.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.2)]
  unfold Y
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hab) h]

theorem odd_ratio (_ha : 0 < α) (hb : 0 < b) (hv : v ∈ arc) :
    oddEq b α v = 0 ↔ R v = 2*α/b := by
  have hd := denom_pos hv
  rw [oddEq,R,P]
  field_simp
  unfold denom
  constructor <;> intro h <;> linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
