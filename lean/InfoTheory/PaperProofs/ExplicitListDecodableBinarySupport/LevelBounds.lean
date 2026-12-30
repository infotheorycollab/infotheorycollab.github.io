import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.LevelIntegral

/-! The height and width bounds for a level, with a strict improvement
over a single hard pass at every interior threshold. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory

variable {b e R x : ℝ} (w : Window R b e)

theorem Q_upper (hw : Window R b e) : Q R b e ≤ u (b+R)*(1-R/(e-b)) := by
  rw [Q_stop hw.left hw.right hw.pos hw.width]
  have hc := (u_maps hw.idx).1.le
  refine (intervalIntegral.integral_mono_on hc (level_int hw.pos b e _ _)
      (intervalIntegrable_const (c := (1-R/(e-b)))) ?_).trans_eq ?_
  · intro t _
    rw [← gain_active hw.width.le]
    exact gain_mono hw.pos (sub_le_sub_right (min_le_right (c t) e) b)
  · rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem Q_lower (hw : Window R b e) : u e*(1-R/(e-b)) ≤ Q R b e := by
  rw [← hw.flat]
  have hu := u_mem hw.mem
  exact intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
    (Filter.Eventually.of_forall fun _ => gain_nonneg hw.pos _) (level_int hw.pos b e _ _)

theorem Q_cont (hb : 0 ≤ b) (he : e ≤ 1) :
    ContinuousOn (fun r => Q r b e) (Ioo 0 (e-b)) := by
  have heq : EqOn (fun r => Q r b e) (fun r => r*area b r (e-b)) (Ioo 0 (e-b)) :=
    fun r hr => Q_closed (show Window r b e from ⟨hb,he,hr.1,hr.2⟩)
  apply ContinuousOn.congr _ heq
  intro r hr
  have h₀ : 0 < r/2 := half_pos hr.1
  have h₁ := (half_lt_self hr.1).trans hr.2
  have hi := kernel_int hb h₀ (sub_le_sub_right he b) h₁.le
  have hp := intervalIntegral.continuousOn_primitive_interval' hi right_mem_uIcc
  rw [uIcc_of_le h₁.le] at hp
  have hs : ContinuousOn (fun y => area b y (e-b)) (Icc (r/2) (e-b)) := by
    apply hp.neg.congr
    intro z _
    exact intervalIntegral.integral_symm _ _
  exact (continuousAt_id.mul (hs.continuousAt
    (Icc_mem_nhds (half_lt_self hr.1) hr.2))).continuousWithinAt

theorem P_cont : ContinuousOn P (Ioo 0 1) := by
  have hc := Q_cont (b := 0) (e := 1) le_rfl le_rfl
  rw [sub_zero] at hc
  exact hc.congr (fun _ hr => (Q_full hr).symm)

theorem P_strict : StrictAntiOn P (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [← Q_full hs,← Q_full hr]
  exact Q_strict 0 le_rfl (by simpa using hr) (by simpa using hs) hrs

theorem P_upper (hr : R ∈ Ioo (0:ℝ) 1) : P R ≤ u R*(1-R) := by
  have hw : Window R 0 1 := ⟨le_rfl,le_rfl,hr.1,by simpa using hr.2⟩
  simpa only [Q_full hr,zero_add,sub_zero,div_one] using Q_upper hw

theorem P_lt (hr : R ∈ Ioo (0:ℝ) 1) : P R < u R := by
  exact (P_upper hr).trans_lt (by nlinarith [(u_maps hr).1,hr.1])

lemma P_slice (hr : R ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo R 1) :
    u x*(1-R/x) < P R := by
  have hh : x ∈ Ioo (0:ℝ) 1 := ⟨hr.1.trans hx.1,hx.2⟩
  have hu := u_maps hh
  have hf := level_cont hr.1 0 1
  rw [← Q_full hr]
  refine lt_of_lt_of_le ?_ (intervalIntegral.integral_mono_interval le_rfl hu.1.le hu.2.le
    (Filter.Eventually.of_forall fun t => gain_nonneg hr.1 (min (c t) 1 - 0))
    (level_int hr.1 0 1 _ _))
  have hconst : (∫ _ in (0:ℝ)..u x, 1-R/x) = u x*(1-R/x) := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [← hconst]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu.1
    continuousOn_const hf.continuousOn ?_ ⟨0,⟨le_rfl,hu.1.le⟩,?_⟩
  · intro t ht
    have h := c_strict.antitoneOn ⟨ht.1.le,ht.2.trans hu.2.le⟩
      (u_mem (Ioo_subset_Icc_self hh)) ht.2
    rw [c_u (Ioo_subset_Icc_self hh)] at h
    change 1-R/x ≤ gain R (min (c t) 1-0)
    rw [← gain_active hx.1.le,sub_zero]
    exact gain_mono hr.1 (le_min h hx.2.le)
  · simp only [level,c_zero,min_self,sub_zero,gain_active hr.2.le]
    exact sub_lt_sub_left (div_lt_div_of_pos_left hr.1 hh.1 hx.2) _

open Lean in
run_cmd do
  for n in #[``Q_upper, ``Q_lower, ``Q_cont, ``P_cont, ``P_strict,
      ``P_upper, ``P_lt, ``P_slice] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
