import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Integral

/-! Level and single-outer closed forms. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

structure Window (R b e : ℝ) : Prop where
  left : 0 ≤ b
  right : e ≤ 1
  pos : 0 < R
  width : R < e-b

variable {b e R t : ℝ} (w : Window R b e)
include w

lemma Window.input : b+R ∈ Ioo (0:ℝ) e :=
  ⟨add_pos_of_nonneg_of_pos w.left w.pos,by linarith [w.width]⟩

lemma Window.idx : b+R ∈ Ioo (0:ℝ) 1 := ⟨w.input.1,w.input.2.trans_le w.right⟩

lemma Window.rate : R ∈ Ioo (0:ℝ) 1 := ⟨w.pos,by linarith [w.left,w.idx.2]⟩

lemma Window.mem : e ∈ Icc (0:ℝ) 1 := ⟨(w.input.1.trans w.input.2).le,w.right⟩

lemma Window.ends : u e < u (b+R) :=
  u_strict (Ioo_subset_Icc_self w.idx) w.mem w.input.2

lemma Window.clip (ht : t ∈ Icc (u e) (u (b+R))) : t ∈ Icc (0:ℝ) (1/2) :=
  ⟨(u_mem w.mem).1.trans ht.1,ht.2.trans (u_maps w.idx).2.le⟩

lemma Window.bounds (ht : t ∈ Icc (u e) (u (b+R))) : c t ∈ Icc (b+R) e := by
  have hl := c_strict.antitoneOn (w.clip ht) (u_mem (Ioo_subset_Icc_self w.idx)) ht.2
  have hu := c_strict.antitoneOn (u_mem w.mem) (w.clip ht) ht.1
  rw [c_u w.mem] at hu
  rw [c_u (Ioo_subset_Icc_self w.idx)] at hl
  exact ⟨hl,hu⟩

lemma Window.flat :
    (∫ t in (0:ℝ)..u e, level b e R t) = u e * (1-R/(e-b)) := by
  have hu := u_mem w.mem
  rw [intervalIntegral.integral_congr (g := fun _ => 1-R/(e-b)),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [uIcc_of_le hu.1]
  intro t ht
  have hh := c_strict.antitoneOn ⟨ht.1,ht.2.trans hu.2⟩ hu ht.2
  rw [c_u w.mem] at hh
  change gain R (min (c t) e - b) = 1-R/(e-b)
  rw [min_eq_right hh,gain_active w.width.le]

lemma Window.potential_cont :
    ContinuousOn (potential b R) (Icc (u e) (u (b+R))) := by
  have hm : MapsTo (fun t => c t-b) (Icc (u e) (u (b+R))) (Icc R (e-b)) := by
    intro t ht
    have hh := w.bounds ht
    change c t-b ∈ Icc R (e-b)
    constructor <;> linarith [hh.1,hh.2]
  have hc : ContinuousOn (fun t => c t-b) (Icc (u e) (u (b+R))) :=
    (c_cont.sub continuous_const).continuousOn
  have ha := (area_cont w.left w.pos (sub_le_sub_right w.right b) w.width.le).comp hc hm
  exact (continuousOn_id.mul (continuousOn_const.sub (continuousOn_const.div hc
    (fun _ ht => (w.pos.trans_le (hm ht).1).ne')))).sub (continuousOn_const.mul ha)

lemma Window.ramp :
    (∫ t in u e..u (b+R), level b e R t) =
      potential b R (u (b+R)) - potential b R (u e) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le w.ends.le w.potential_cont
    ?_ (level_int w.pos b e _ _)
  intro t ht
  have hm := w.clip (Ioo_subset_Icc_self ht)
  have h := c_strict hm (u_mem (Ioo_subset_Icc_self w.idx)) ht.2
  rw [c_u (Ioo_subset_Icc_self w.idx)] at h
  rw [level,min_eq_left (w.bounds (Ioo_subset_Icc_self ht)).2,gain_active (by linarith : R ≤ c t-b)]
  exact potential_der w.left w.pos
    ⟨(u_mem w.mem).1.trans_lt ht.1,ht.2.trans (u_maps w.idx).2⟩ h

/-- Lemma 2(i), evaluated at the two endpoints of the ramp. -/
theorem Q_closed : Q R b e = R * ∫ y in R..(e-b), u (b+y)/y^2 := by
  rw [Q_stop w.left w.right w.pos w.width,
    ← intervalIntegral.integral_add_adjacent_intervals
      (level_int w.pos b e 0 (u e)) (level_int w.pos b e (u e) (u (b+R))),
    w.flat,w.ramp,potential,potential,c_u w.mem,c_u (Ioo_subset_Icc_self w.idx),
    show b+R-b = R by ring,div_self w.pos.ne',area,intervalIntegral.integral_same,area]
  unfold kernel
  ring

omit w in
theorem P_closed (hr : R ∈ Ioo (0:ℝ) 1) :
    P R = R * ∫ y in R..1, u y/y^2 := by
  have h := Q_closed (show Window R 0 1 from ⟨le_rfl,le_rfl,hr.1,by simpa using hr.2⟩)
  simpa only [zero_add,sub_zero,Q_full hr] using h

open Lean in
run_cmd do
  for n in #[``Window, ``Window.input, ``Window.idx, ``Window.rate, ``Window.mem,
      ``Window.ends, ``Window.clip, ``Window.bounds, ``Window.flat, ``Window.potential_cont,
      ``Window.ramp, ``Q_closed, ``P_closed] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
