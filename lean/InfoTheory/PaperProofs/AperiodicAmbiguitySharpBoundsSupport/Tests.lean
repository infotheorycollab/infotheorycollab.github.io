module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Level

/-! Finite sign tests for enclosing variational levels. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set
variable {α β b u c x : ℝ}

theorem principal_bound (ha : 0 < α) (ha' : α ≤ 1)
    (hu : u ∈ Ioo 0 π) (he : evenEq 3 α u = 0) : u < 2.05 := by
  have hb : 2*α < 3 := by linarith
  obtain ⟨v,hv,hv',hs⟩ := even_root ha hb
  have hh := value_inj ha hb hu.1 hv.1 ((leading_even ha hb hu he).unique
    (leading_even ha hb hv hv'))
  rw [hh]
  apply (hs 2.05 ⟨by norm_num,by linarith [pi_gt_three]⟩).2.mp
  have hc : cos 2.05 ≤ -0.45 := by
    have hx : 0.479 ≤ 2.05-π/2 := by linarith [pi_lt_d4]
    have hs' := sin_gt_sub_cube (show 0 < 2.05-π/2 by linarith)
    rw [sin_sub_pi_div_two] at hs'
    linarith [pow_le_pow_left₀ (show 0 ≤ 2.05-π/2 by linarith)
      (show 2.05-π/2 ≤ 0.48 by linarith [pi_gt_d4]) 3]
  have hp := sin_pos_of_mem_Ioo (show (2.05 : ℝ) ∈ Ioo 0 π from
    ⟨by norm_num,by linarith [pi_gt_three]⟩)
  have hs' : sin 2.05 ≤ 0.9 := by nlinarith [sin_sq_add_cos_sq 2.05]
  have h₁ : 5/3 ≤ coeff 3 α := by
    unfold coeff
    field_simp
    nlinarith [mul_nonneg ha.le (show 0 ≤ 1-α^2 by nlinarith),sq_nonneg (1-α)]
  have h₂ : 2.05*(5/3)-8/2.05 ≤ 2.05*coeff 3 α-4*α*(3-α)/2.05 := by
    have h : 4*α*(3-α) ≤ 8 := by nlinarith [sq_nonneg (1-α)]
    exact sub_le_sub (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (div_le_div_of_nonneg_right h (by norm_num))
  have h₃ : 1 ≤ (3-2*α)^2 := by nlinarith [sq_nonneg (1-α)]
  unfold evenEq
  linarith [mul_le_mul_of_nonneg_right h₂ hp.le,
    mul_le_mul_of_nonpos_right h₃ (show cos 2.05 ≤ 0 by linarith)]

theorem positive_test (ha : 0 < β) (ha' : α ≤ 1) (h : β ≤ α)
    (hb : 2*β < b) (hx : x ∈ Ioo 0 π) (he : 0 < evenEq b β x)
    (ho : 0 < oddEq b β x) (hc : 0 < c) (hm : c⁻¹ ≤ value b β x) :
    4-b < variational 2 c α := by
  obtain ⟨u,hu,he',hs⟩ := even_root ha hb
  obtain ⟨v,_,_,hs'⟩ := odd_root ha hb
  have h₁ := (hs x hx).2.mp he
  have h₂ := (hs' x hx).1.mp ho
  have hu' := (hs' u hu).1.mpr (h₁.trans h₂)
  exact (even_trial ha ha' h hb hu he' hu'.le hc).2
    (hm.trans_lt ((value_anti ha hb hu.1 hx.1).mpr h₁))

theorem negative_test (ha : 0 < α) (ha' : α ≤ 1) (hb : 2*α < b)
    (hx : x ∈ Ioo 0 π) (he : evenEq b α x < 0) (ho : 0 < oddEq b α x)
    (_hc : 0 < c) (hm : value b α x ≤ c⁻¹) : variational 2 c α ≤ 4-b := by
  obtain ⟨u,hu,he',hs⟩ := even_root ha hb
  obtain ⟨v,hv,ho',hs'⟩ := odd_root ha hb
  have hv' : 0 < v := by linarith [hv.1,pi_pos]
  have ht := leading_even ha hb hu he'
  have ht' := leading_odd ha hb ⟨hv',hv.2⟩ ho'
  have h₁ := ((value_anti ha hb hx.1 hu.1).mpr ((hs x hx).1.mp he)).le.trans hm
  have h₂ := ((value_anti ha hb hx.1 hv').mpr ((hs' x hx).1.mp ho)).le.trans hm
  have := weight_exists ha
  apply ciSup_le
  intro w
  have hf := weight_adm w
  obtain ⟨hp,hq⟩ := parity_adm ha hf
  have hh := add_le_add ((ht.2.2.2 _ hp).trans (mul_le_mul_of_nonneg_right h₁
    (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)))
    ((ht'.2.2.2 _ hq).trans (mul_le_mul_of_nonneg_right h₂
    (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)))
  rw [parity_form ha hf,← mul_add,parity_norm ha hf,full_eq ha',norm2_weight] at hh
  rw [functional,div_le_iff₀ (J_pos w 1 ha')]
  norm_num [Nat.factorial]
  linarith

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
