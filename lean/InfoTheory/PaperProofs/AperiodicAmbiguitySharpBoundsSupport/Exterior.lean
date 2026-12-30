module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Free

/-! Exterior KKT condition in coordinates centered on the active support. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set MeasureTheory

variable {α β b v t : ℝ} {f : ℝ → ℝ}

def centered (β b : ℝ) (f : Fn) (t : ℝ) := op β (fullK b) (mirror β f) (β/2+t)

theorem paired (hβ : 0 < β) (hf : Continuous f) (b t : ℝ) :
    centered β b f t = ∫ y, f y * (fullK b t y + fullK b t (-y)) ∂cm (β/2) := by
  have hg := continuous_adm (h := β) (show Continuous (mirror β f) by unfold mirror;fun_prop)
  rw [centered,op,(slices hβ ((full_kernel b).int hg.int _)).2.2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [mirror,fullK,show β/2-y-β/2 = -y by ring,add_sub_cancel_left,
    abs_neg,abs_of_nonneg hy.1,show β/2+t-(β/2+y) = t-y by ring,
    show β/2+t-(β/2-y) = t-(-y) by ring]
  ring

theorem exterior_formula (hβ : 0 < β) (hf : Continuous f) (b : ℝ) (ht : β/2 < |t|) :
    centered β b f t = centered β b f (β/2) +
      (|t|-β/2)*(2*(|t|+β/2)-b) * (∫ y, mirror β f y ∂cm β) := by
  have hi := continuous_adm (h := β/2) (show Continuous
    (fun y => f y * (fullK b (β/2) y + fullK b (β/2) (-y))) by unfold fullK;fun_prop)
  have hj := (continuous_adm (h := β/2) hf).int
  rw [paired hβ hf,paired hβ hf,mirror_mass hβ hf,← mul_assoc,← integral_const_mul,
    ← integral_add hi.int (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [fullK, abs_of_nonneg (sub_nonneg.mpr hy.2),
    abs_of_nonneg (show 0 ≤ β/2- -y by linarith [hy.1])]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h] at ht ⊢
    rw [abs_of_nonneg (by linarith [hy.2] : 0 ≤ t-y),
      abs_of_nonneg (by linarith [hy.1] : 0 ≤ t- -y)]
    ring
  rw [abs_of_nonpos h] at ht ⊢
  rw [abs_of_nonpos (by linarith [hy.1] : t-y ≤ 0),
    abs_of_nonpos (by linarith [hy.2] : t- -y ≤ 0)]
  ring

theorem kkt (ha : α ≤ 1) (hβ : β ∈ Ioo 0 α) (hb : b ∈ Ioo 2 4) (hs : system b β v) :
    (∀ t, |t| ≤ β/2 → 0 ≤ cos (2*v/β*t)-cos v ∧
      centered β b (evenW b β v) t = value b β v*(cos (2*v/β*t)-cos v)) ∧
    (∀ t, β/2 < |t| → |t| ≤ α/2 → centered β b (evenW b β v) t < 0) := by
  have h₁ := hβ.1
  have h₂ : 2*β < b := by linarith [hb.1,hβ.2]
  have hv : v ∈ Ioo 0 π := ⟨arc_pos (Ioo_subset_Icc_self hs.1),hs.1.2⟩
  have he := (system_even h₁ (Ioo_subset_Icc_self hb) hs).1
  have hf : Continuous (evenW b β v) := by unfold evenW wave;fun_prop
  have hz : evenW b β v (β/2) = 0 := by rw [even_end h₁ h₂ hv.1,hs.2.1,zero_div]
  have ho : offset b β v = -cos v := by
    simp [evenW,wave,phase_end h₁] at hz
    linarith
  have hi := mirror_eigen h₁ hf (leading_even h₁ h₂ hv he).1
  have hi' (t) (ht : |t| ≤ β/2) :
      centered β b (evenW b β v) t = value b β v * evenW b β v |t| := by
    rw [centered,hi _ ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩,
      mirror,add_sub_cancel_left]
  constructor
  · intro t ht
    have ht' : β/2+t ∈ Icc 0 β := ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩
    have hh := even_floor h₁ hv b ht'
    rw [hz,mirror,add_sub_cancel_left] at hh
    have hw : evenW b β v |t| = cos (2*v/β*t)-cos v := by
      rcases le_total 0 t with h|h
      · simp [evenW,wave,ho,abs_of_nonneg h,sub_eq_add_neg]
      simp [evenW,wave,ho,abs_of_nonpos h,sub_eq_add_neg]
    exact ⟨hw ▸ hh,by rw [hi' _ ht,hw]⟩
  intro t ht ht'
  have hm : 0 < ∫ y, mirror β (evenW b β v) y ∂cm β := by
    rw [mirror_mass h₁ hf,evenW,wave_mass h₁ hv.1]
    have hp := sin_pos_of_mem_Ioo hv
    have hv' := hv.1
    have hd := sub_pos.mpr h₂
    simp only [offset,zero_mul,zero_div,add_zero]
    positivity
  rw [exterior_formula h₁ hf b ht,hi' _ (abs_of_pos (half_pos h₁)).le,
    abs_of_pos (half_pos h₁),hz,mul_zero,zero_add]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ht)
    (by linarith [hb.1,hβ.2])) hm

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
