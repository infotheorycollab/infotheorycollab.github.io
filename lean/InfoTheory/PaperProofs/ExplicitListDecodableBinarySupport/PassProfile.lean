import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BZ

/-! The converse profile has exactly the radius for its area. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
open Real Set MeasureTheory

def profile (r y : ℝ) := u (r/max r y)

variable {r x y : ℝ}

lemma profile_index (hr : r ∈ Ioo (0:ℝ) 1) (hy : y ≤ 1) :
    r/max r y ∈ Icc r 1 := by
  have hp := hr.1.trans_le (le_max_left r y)
  exact ⟨(le_div_iff₀ hp).mpr (mul_le_of_le_one_right hr.1.le (max_le hr.2.le hy)),
    (div_le_one hp).mpr (le_max_left _ _)⟩

lemma profile_cont (hr : r ∈ Ioo (0:ℝ) 1) : ContinuousOn (profile r) (Icc 0 1) := by
  have h : Continuous (fun x => r/max r x) := continuous_const.div
    (continuous_const.max continuous_id) (fun t => (hr.1.trans_le (le_max_left r t)).ne')
  exact u_cont.comp h.continuousOn (fun _ hy =>
    Icc_subset_Icc hr.1.le le_rfl (profile_index hr hy.2))

lemma profile_mono (hr : r ∈ Ioo (0:ℝ) 1) : MonotoneOn (profile r) (Icc 0 1) :=
  fun x hx y hy h => u_strict.antitoneOn
    (Icc_subset_Icc hr.1.le le_rfl (profile_index hr hy.2))
    (Icc_subset_Icc hr.1.le le_rfl (profile_index hr hx.2))
    (div_le_div_of_nonneg_left hr.1.le (hr.1.trans_le (le_max_left _ _)) (max_le_max le_rfl h))

lemma profile_mem (hr : r ∈ Ioo (0:ℝ) 1) (hy : y ≤ 1) :
    profile r y ∈ Icc 0 (u r) :=
  let h := profile_index hr hy
  let h' := Icc_subset_Icc hr.1.le le_rfl h
  ⟨(u_mem h').1,u_strict.antitoneOn (Ioo_subset_Icc_self hr) h' h.1⟩

lemma profile_late (hr : r ∈ Ioo (0:ℝ) 1) (hy : y ≤ 1) (hx : 0 < x) (ht : r/x < y) :
    c (profile r y) < x := by
  rw [profile,c_u (Icc_subset_Icc hr.1.le le_rfl (profile_index hr hy))]
  have hm := hr.1.trans_le (le_max_left r y)
  rw [div_lt_iff₀ hm,mul_comm]
  exact ((div_lt_iff₀ hx).mp ht).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hx.le)

lemma profile_area (hr : r ∈ Ioo (0:ℝ) 1) : (∫ y in (0:ℝ)..1, profile r y) = P r := by
  have h₀ : (∫ y in (0:ℝ)..r, profile r y) = 0 := by
    have he : EqOn (profile r) (fun _ => 0) (uIcc 0 r) := by
      rw [uIcc_of_le hr.1.le]
      intro x hx
      rw [profile,max_eq_left hx.2,div_self hr.1.ne',u_one]
    rw [intervalIntegral.integral_congr he]
    simp
  have hl := ((profile_cont hr).mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc
    (μ:=volume) hr.1.le
  have hh := ((profile_cont hr).mono (Icc_subset_Icc hr.1.le le_rfl)).intervalIntegrable_of_Icc
    (μ:=volume) hr.2.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hh,h₀,zero_add]
  have hp (y) (hy : y ∈ uIcc r 1) : 0 < y := hr.1.trans_le ((uIcc_of_le hr.2.le) ▸ hy : y ∈ Icc r 1).1
  have hd (y) (hy : y ∈ uIcc r 1) :
      HasDerivAt (fun z : ℝ => r/z) (-r/y^2) y := by
    convert (hasDerivAt_const y r).div (hasDerivAt_id' y) (hp y hy).ne' using 1 <;> simp
  have hn : ContinuousOn (fun y => -r/y^2) (uIcc r 1) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun y hy => (sq_pos_of_pos (hp y hy)).ne')
  have hm : (fun z => r/z) '' uIcc r 1 ⊆ Icc 0 1 := by
    rw [uIcc_of_le hr.2.le]
    rintro _ ⟨y,hy,rfl⟩
    have h := profile_index hr hy.2
    rw [max_eq_right hy.1] at h
    exact Icc_subset_Icc hr.1.le le_rfl h
  have he := intervalIntegral.integral_comp_mul_deriv' hd hn ((profile_cont hr).mono hm)
  simp only [div_self hr.1.ne',div_one] at he
  rw [intervalIntegral.integral_symm,← he,P_closed hr,
    ← intervalIntegral.integral_neg,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun y hy => ?_)
  rw [uIcc_of_le hr.2.le] at hy
  have h := profile_index hr hy.2
  rw [max_eq_right hy.1] at h
  simp only [Function.comp_apply,profile,max_eq_right h.1,
    show r/(r/y) = y by field_simp [hr.1.ne']]
  ring

open Lean in
run_cmd do
  for n in #[``profile, ``profile_index, ``profile_cont, ``profile_mono, ``profile_mem,
      ``profile_late, ``profile_area] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Pass
end
