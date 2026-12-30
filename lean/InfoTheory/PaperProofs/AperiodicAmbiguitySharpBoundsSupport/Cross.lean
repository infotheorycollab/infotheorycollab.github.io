module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Boundary
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Tests

/-! Unique spectral crossing and exact free-boundary system. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set

variable {α β b t u v x : ℝ}

theorem root_order (ha : 0 < α) (hb : 2*α < b) (hu : u ∈ Ioo 0 π)
    (he : evenEq b α u = 0) (hv : v ∈ Ioo (π/2) π) :
    (0 < evenEq b α v ↔ u < v) ∧ (evenEq b α v < 0 ↔ v < u) ∧
    (evenEq b α v = 0 ↔ u = v) := by
  obtain ⟨x,hx,hx',hs⟩ := even_root ha hb
  have h := value_inj ha hb hu.1 hx.1 ((leading_even ha hb hu he).unique (leading_even ha hb hx hx'))
  subst x
  have hv' : v ∈ Ioo 0 π := ⟨by linarith [hv.1,pi_pos],hv.2⟩
  exact ⟨(hs v hv').2,(hs v hv').1,
    fun he' => value_inj ha hb hu.1 hv'.1 ((leading_even ha hb hu he).unique
      (leading_even ha hb hv' he')),fun h' => h' ▸ he⟩

theorem width_compare (_hb : 0 < b) (_hv : v ∈ arc) (hr : R v = 2*α/b) :
    width v = B v * α / b := by rw [width,hr];ring

theorem crossing (ha : 0 < α) (ha' : α ≤ 1) (ht : t ∈ Ioo (π/2) π)
    (ht' : width t = α) (hb : b ∈ Ioo 2 4) (hu : u ∈ Ioo 0 π)
    (he : evenEq b α u = 0) (hv : v ∈ Ioo (π/2) π) (ho : oddEq b α v = 0) :
    (u < v ↔ B t < b) ∧ (v < u ↔ b < B t) ∧ (u = v ↔ b = B t) := by
  have hp : 0 < b := by linarith [hb.1]
  have ht₀ := Ioo_subset_Icc_self ht
  have hv₀ := Ioo_subset_Icc_self hv
  have hw := width_compare hp hv₀ ((odd_ratio ha hp hv₀).mp ho)
  have hl : B v < b → B t < b := by
    intro h
    have hx : width v < width t := by rw [hw,ht',div_lt_iff₀ hp];nlinarith
    have h₁ := (width_strict.lt_iff_lt hv₀ ht₀).mp hx
    have hs : R v < R t := r_strict hv₀ ht₀ h₁
    rw [(odd_ratio ha hp hv₀).mp ho,show R t = 2*α/B t from
      (eq_div_iff (b_pos ht₀).ne').mpr (by unfold width at ht';linarith)] at hs
    rw [div_lt_div_iff₀ hp (b_pos ht₀)] at hs
    nlinarith
  have hr : b < B v → b < B t := by
    intro h
    have hx : width t < width v := by rw [hw,ht',lt_div_iff₀ hp];nlinarith
    have h₁ := (width_strict.lt_iff_lt ht₀ hv₀).mp hx
    have hs : R t < R v := r_strict ht₀ hv₀ h₁
    rw [(odd_ratio ha hp hv₀).mp ho,show R t = 2*α/B t from
      (eq_div_iff (b_pos ht₀).ne').mpr (by unfold width at ht';linarith)] at hs
    rw [div_lt_div_iff₀ (b_pos ht₀) hp] at hs
    nlinarith
  have hm : b = B v → b = B t := by
    intro h
    have hh : width v = width t := by rw [hw,ht',← h];field_simp
    exact h.trans (congrArg B (width_strict.injOn hv₀ ht₀ hh))
  obtain ⟨h₁,h₂,h₃⟩ := root_order ha (by linarith [hb.1]) hu he hv
  obtain ⟨h₄,h₅,h₆⟩ := sign_test ha (Ioo_subset_Icc_self hb) hv ho
  rw [← h₁,← h₂,← h₃,h₄,h₅,h₆]
  rcases lt_trichotomy b (B v) with hh|hh|hh
  · have h := hr hh
    exact ⟨iff_of_false hh.not_gt h.not_gt,iff_of_true hh h,iff_of_false hh.ne h.ne⟩
  · have h := hm hh
    simp [← hh,← h]
  have h := hl hh
  exact ⟨iff_of_true hh h,iff_of_false hh.not_gt h.not_gt,iff_of_false hh.ne' h.ne'⟩

def system (b β v : ℝ) :=
  v ∈ Ioo (π/2) π ∧ oddEq b β v = 0 ∧ v^2 = 2*b*β^2 / D b β

theorem system_iff (ha : 0 < β) (hb : b ∈ Icc 2 4) (hv : v ∈ Ioo (π/2) π) :
    system b β v ↔ b = B v ∧ β = width v := by
  have hp : 0 < b := by linarith [hb.1]
  have hv₀ := Ioo_subset_Icc_self hv
  have hv' := arc_pos hv₀
  have he (ho : oddEq b β v = 0) : v^2 = 2*b*β^2 / D b β ↔ b = B v := by
    have hd := difference ha hp hv₀ ho
    have h : D b β = 2*b*β^2/v^2 ↔ b = B v := by
      rw [← sub_eq_zero,hd,← b_y hv₀,mul_eq_zero,sub_eq_zero]
      simp [hp.ne',y_strict.eq_iff_eq hb (b_in hv₀)]
    rw [← h]
    constructor
    · intro h₁
      have hd' : D b β ≠ 0 := by intro hd';rw [hd',div_zero] at h₁; nlinarith
      rw [eq_div_iff hd'] at h₁
      rw [eq_div_iff (by positivity : v^2 ≠ 0)]
      linarith
    intro h₁
    rw [h₁]
    field_simp
  constructor
  · rintro ⟨_,ho,h₁⟩
    have hh := (he ho).mp h₁
    refine ⟨hh,?_⟩
    rw [width_compare hp hv₀ ((odd_ratio ha hp hv₀).mp ho),← hh]
    field_simp
  rintro ⟨h₁,h₂⟩
  have ho := (odd_ratio ha hp hv₀).mpr (by rw [h₂,width,← h₁];field_simp)
  exact ⟨hv,ho,(he ho).mpr h₁⟩

theorem system_even (ha : 0 < β) (hb : b ∈ Icc 2 4) (hs : system b β v) :
    evenEq b β v = 0 ∧ value b β v = D b β/4 ∧ value b β v = massParam v := by
  obtain ⟨h₁,h₂⟩ := (system_iff ha hb hs.1).mp hs
  have hv₀ := Ioo_subset_Icc_self hs.1
  have hv := arc_pos hv₀
  have hd := difference ha (by linarith [hb.1] : 0 < b) hv₀ hs.2.1
  rw [← b_y hv₀,← h₁,sub_self,mul_zero] at hd
  refine ⟨(sign_test ha hb hs.1 hs.2.1).2.2.mpr h₁,?_,?_⟩
  · unfold value;rw [sub_eq_zero.mp hd];ring
  rw [h₁,h₂,width,R,value,massParam]
  field_simp
  ring

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
