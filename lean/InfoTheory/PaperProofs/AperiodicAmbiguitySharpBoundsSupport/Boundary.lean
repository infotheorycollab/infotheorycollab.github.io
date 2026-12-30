module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Param

/-! Scalar free-boundary curve and exact sign of the even equation at
the principal odd root. All branch selections are proved on closed intervals. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set

def B (v : ℝ) := 4/(1+√(1-4*F v))
def width (v : ℝ) := B v * R v / 2
def massParam (v : ℝ) := B v ^ 3 * P v ^ 2 / 8

variable {v x b α : ℝ}

theorem disc (hv : v ∈ arc) : 0 < 1-4*F v := by linarith [(f_bounds hv).2]

theorem b_bounds (hv : v ∈ arc) : 2 ≤ B v ∧ B v < 3 := by
  have hs := sqrt_nonneg (1-4*F v)
  have he := sq_sqrt (disc hv).le
  have hh : 1/3 < √(1-4*F v) := by nlinarith [(f_bounds hv).2]
  have hl : √(1-4*F v) ≤ 1 := by nlinarith [(f_bounds hv).1]
  unfold B
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem b_y (hv : v ∈ arc) : Y (B v) = F v := by
  have hs := sqrt_nonneg (1-4*F v)
  have he := sq_sqrt (disc hv).le
  unfold Y B
  field_simp
  linarith

theorem b_in (hv : v ∈ arc) : B v ∈ Icc 2 4 :=
  ⟨(b_bounds hv).1,by linarith [(b_bounds hv).2]⟩

theorem b_pos (hv : v ∈ arc) : 0 < B v := by linarith [(b_bounds hv).1]

theorem b_strict : StrictMonoOn B arc := by
  intro x hx y hy hxy
  by_contra! hh
  have h := y_strict.monotoneOn (b_in hy) (b_in hx) hh
  rw [b_y hx,b_y hy] at h
  exact (f_strict hx hy hxy).not_ge h

theorem b_cont : ContinuousOn B arc := by
  have hd : ContinuousOn (fun v => 1-4*F v) arc :=
    continuousOn_const.sub (continuousOn_const.mul f_cont)
  exact continuousOn_const.div (continuousOn_const.add hd.sqrt) (fun v _ => by positivity)

theorem r_nonneg (hv : v ∈ arc) : 0 ≤ R v := mul_nonneg (arc_pos hv).le (p_nonneg hv)

theorem width_strict : StrictMonoOn width arc := by
  intro x hx y hy hxy
  unfold width
  exact div_lt_div_of_pos_right ((mul_le_mul_of_nonneg_right
    (b_strict hx hy hxy).le (r_nonneg hx)).trans_lt
    (mul_lt_mul_of_pos_left (r_strict hx hy hxy) (b_pos hy))) (by norm_num)

theorem mass_strict : StrictMonoOn massParam arc := by
  intro x hx y hy hxy
  unfold massParam
  have hh : P x^2 < P y^2 := by nlinarith [p_strict hx hy hxy,p_nonneg hx]
  exact div_lt_div_of_pos_right ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (b_pos hx).le (b_strict hx hy hxy).le 3) (sq_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hh (pow_pos (b_pos hy) _))) (by norm_num)

theorem width_cont : ContinuousOn width arc := (b_cont.mul r_cont).div_const 2
theorem mass_cont : ContinuousOn massParam arc := ((b_cont.pow 3).mul (p_cont.pow 2)).div_const 8

@[simp] theorem b_left : B (π/2) = 2 := by norm_num [B]
@[simp] theorem width_left : width (π/2) = 0 := by simp [width]
@[simp] theorem mass_left : massParam (π/2) = 0 := by simp [massParam]

theorem width_right : 1 < width π := by
  have h := b_strict arc_left arc_right (by linarith [pi_pos] : π/2 < π)
  rw [b_left] at h
  rw [width,r_right]
  linarith

theorem touch_param (ha : 0 < α) (ha' : α ≤ 1) :
    ∃! v, v ∈ Ioo (π/2) π ∧ width v = α := by
  have h : α ∈ Icc (width (π/2)) (width π) := ⟨by rw [width_left];exact ha.le,
    ha'.trans width_right.le⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc arc_right.1 width_cont h
  refine ⟨v,⟨⟨lt_of_le_of_ne hv.1 ?_,lt_of_le_of_ne hv.2 ?_⟩,he⟩,?_⟩
  · rintro rfl;rw [width_left] at he;linarith
  · rintro rfl;linarith [width_right]
  rintro x ⟨hx,hx'⟩
  exact width_strict.injOn (Ioo_subset_Icc_self hx) hv (hx'.trans he.symm)

def D (b α : ℝ) := 2*(b-2)*b - b^2*α + 2*b*α^2 - 4*α^3/3

theorem even_at_odd (ha : 0 < α) (_hb : 0 < b) (hv : v ∈ arc)
    (ho : oddEq b α v = 0) :
    evenEq b α v = v*sin v/α * (D b α - 2*b*α^2/v^2) := by
  have hp := arc_pos hv
  unfold oddEq at ho
  unfold evenEq coeff D
  field_simp
  linear_combination -3*α*(b-2*α)*ho

theorem difference (ha : 0 < α) (hb : 0 < b) (hv : v ∈ arc)
    (ho : oddEq b α v = 0) :
    D b α - 2*b*α^2/v^2 = b^3*(Y b-F v) := by
  have hp := arc_pos hv
  have hr := (odd_ratio ha hb hv).mp ho
  have he : P v = 2*α/b/v := (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans hr)
  rw [F,hr,he,Y,D]
  field_simp
  ring

theorem sign_test (ha : 0 < α) (hb : b ∈ Icc 2 4) (hv : v ∈ Ioo (π/2) π)
    (ho : oddEq b α v = 0) :
    (0 < evenEq b α v ↔ B v < b) ∧ (evenEq b α v < 0 ↔ b < B v) ∧
    (evenEq b α v = 0 ↔ b = B v) := by
  have hv' := Ioo_subset_Icc_self hv
  have hp := arc_pos hv'
  have hb' : 0 < b := by linarith [hb.1]
  have hs := sin_pos_of_mem_Ioo (show v ∈ Ioo 0 π from ⟨hp,hv.2⟩)
  rw [even_at_odd ha hb' hv' ho,difference ha hb' hv' ho,← b_y hv',← mul_assoc]
  have h : 0 < v*sin v/α*b^3 := by positivity
  rw [mul_pos_iff_of_pos_left h,show ∀ z : ℝ, v*sin v/α*b^3*z < 0 ↔ z < 0 from fun z => by simpa using (mul_lt_mul_iff_right₀ h (b:=z) (c:=0)),mul_eq_zero,
    sub_pos,sub_neg,sub_eq_zero]
  simpa only [h.ne',false_or] using And.intro (y_strict.lt_iff_lt (b_in hv') hb)
    (And.intro (y_strict.lt_iff_lt hb (b_in hv')) (y_strict.eq_iff_eq hb (b_in hv')))

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
