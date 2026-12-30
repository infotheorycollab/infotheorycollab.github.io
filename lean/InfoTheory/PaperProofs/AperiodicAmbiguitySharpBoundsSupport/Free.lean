module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Cross

/-! Existence and uniqueness on the free branch and the range of K. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set
open scoped Classical
variable {t α b v x : ℝ}

def angle (b : ℝ) : ℝ :=
  if h : ∃ x ∈ arc, B x = b then h.choose else π/2

theorem angle_b (hv : v ∈ arc) : angle (B v) = v := by
  have h : ∃ x ∈ arc, B x = B v := ⟨v,hv,rfl⟩
  rw [angle,dite_eq_left h]
  exact b_strict.injOn h.choose_spec.1 hv h.choose_spec.2

theorem on_arc (ht : t ∈ Ioo (π/2) π) (hx : x ∈ Ioo (π/2) t) : x ∈ arc :=
  ⟨hx.1.le,(hx.2.trans ht.2).le⟩

theorem from_arc (ht : t ∈ Ioo (π/2) π) (hx : x ∈ Ioo (π/2) t) :
    2 < B x ∧ 0 < width x ∧ 0 < massParam x := by
  have hv := on_arc ht hx
  have h₁ := b_strict arc_left hv hx.1
  have h₂ := width_strict arc_left hv hx.1
  have h₃ := mass_strict arc_left hv hx.1
  simpa using And.intro h₁ (And.intro h₂ h₃)

theorem branch (ht : t ∈ Ioo (π/2) π) (hb : b ∈ Ioo 2 (B t)) :
    angle b ∈ Ioo (π/2) t ∧ B (angle b) = b := by
  have h : b ∈ Icc (B (π/2)) (B t) := ⟨by rw [b_left];exact hb.1.le,hb.2.le⟩
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc ht.1.le
    (b_cont.mono (Icc_subset_Icc_right ht.2.le)) h
  have hv : x ∈ arc := ⟨hx.1,hx.2.trans ht.2.le⟩
  rw [← he,angle_b hv]
  exact ⟨⟨lt_of_le_of_ne hx.1 (by rintro rfl;rw [b_left] at he;linarith [hb.1]),
    lt_of_le_of_ne hx.2 (by rintro rfl;linarith [hb.2])⟩,rfl⟩

theorem free_unique (ht : t ∈ Ioo (π/2) π) (ht' : width t = α) (hb : b ∈ Ioo 2 (B t)) :
    ∃! p : ℝ × ℝ, p.1 ∈ Ioo 0 α ∧ system b p.1 p.2 := by
  obtain ⟨hx,hx'⟩ := branch ht hb
  have ho := on_arc ht hx
  have hw := (from_arc ht hx).2.1
  have hb' : b ∈ Icc 2 4 := hx' ▸ b_in ho
  have hm : width (angle b) < α := (width_strict ho (Ioo_subset_Icc_self ht) hx.2).trans_eq ht'
  refine ⟨(width (angle b),angle b),⟨⟨hw,hm⟩,(system_iff hw hb'
    ⟨hx.1,hx.2.trans ht.2⟩).mpr ⟨hx'.symm,rfl⟩⟩,?_⟩
  rintro ⟨β,v⟩ ⟨hβ,hs⟩
  obtain ⟨h₁,h₂⟩ := (system_iff hβ.1 hb' hs.1).mp hs
  have hv : angle b = v := by rw [h₁,angle_b (Ioo_subset_Icc_self hs.1)]
  exact Prod.ext (h₂.trans (congrArg width hv.symm)) hv.symm

def branchK (l : ℝ) := (massParam (angle (4-l)))⁻¹

theorem branch_range (ht : t ∈ Ioo (π/2) π) (hl : x ∈ Ioo (4-B t) 2) :
    angle (4-x) ∈ Ioo (π/2) t ∧ B (angle (4-x)) = 4-x :=
  branch ht ⟨by linarith [hl.2],by linarith [hl.1]⟩

theorem branch_mono (ht : t ∈ Ioo (π/2) π) :
    StrictMonoOn branchK (Ioo (4-B t) 2) := by
  intro x hx y hy hxy
  obtain ⟨hu,hu'⟩ := branch_range ht hx
  obtain ⟨hv,hv'⟩ := branch_range ht hy
  have hu₀ := on_arc ht hu
  have hv₀ := on_arc ht hv
  rw [branchK,branchK,inv_lt_inv₀ (from_arc ht hu).2.2 (from_arc ht hv).2.2]
  exact mass_strict hv₀ hu₀ ((b_strict.lt_iff_lt hv₀ hu₀).mp (by linarith))

theorem branch_bijective (ht : t ∈ Ioo (π/2) π) :
    BijOn branchK (Ioo (4-B t) 2) (Ioi (massParam t)⁻¹) := by
  have ht₀ := Ioo_subset_Icc_self ht
  have hp : 0 < massParam t := by simpa using mass_strict arc_left ht₀ ht.1
  refine ⟨?_,(branch_mono ht).injOn,?_⟩
  · intro x hx
    obtain ⟨hu,_⟩ := branch_range ht hx
    exact (inv_lt_inv₀ hp (from_arc ht hu).2.2).mpr (mass_strict (on_arc ht hu) ht₀ hu.2)
  intro k hk
  change (massParam t)⁻¹ < k at hk
  have hk' := (inv_pos.mpr hp).trans hk
  have hu : k⁻¹ ∈ Ioo (massParam (π/2)) (massParam t) :=
    ⟨by rw [mass_left];positivity,by simpa using (inv_lt_inv₀ hk' (inv_pos.mpr hp)).mpr hk⟩
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.1.le
    (mass_cont.mono (Icc_subset_Icc_right ht.2.le)) (Ioo_subset_Icc_self hu)
  have hv' : v ∈ Ioo (π/2) t := ⟨lt_of_le_of_ne hv.1 (by rintro rfl;exact hu.1.ne he),
    lt_of_le_of_ne hv.2 (by rintro rfl;exact hu.2.ne' he)⟩
  have h₀ := on_arc ht hv'
  refine ⟨4-B v,⟨by linarith [b_strict h₀ ht₀ hv'.2],by linarith [(from_arc ht hv').1]⟩,?_⟩
  rw [branchK,sub_sub_cancel,angle_b h₀,he,inv_inv]

theorem free_lower (ha : α ≤ 1) (ht : t ∈ Ioo (π/2) π) (ht' : width t = α)
    (hl : x ∈ Ioo (4-B t) 2) : x ≤ variational 2 (branchK x) α := by
  obtain ⟨hu,hu'⟩ := branch_range ht hl
  have hu₀ := on_arc ht hu
  have hp := from_arc ht hu
  have hw := (width_strict hu₀ (Ioo_subset_Icc_self ht) hu.2).trans_eq ht'
  have hb : (4-x) ∈ Icc 2 4 := hu' ▸ b_in hu₀
  have hs := (system_iff hp.2.1 hb ⟨hu.1,hu.2.trans ht.2⟩).mpr ⟨hu'.symm,rfl⟩
  obtain ⟨he,_,hm⟩ := system_even hp.2.1 hb hs
  have hh := (even_trial hp.2.1 ha hw.le (by linarith [hb.1] : 2*width (angle (4-x)) < 4-x)
    ⟨arc_pos hu₀,hu.2.trans ht.2⟩ he hs.2.1.ge (inv_pos.mpr hp.2.2)).1
  rw [sub_sub_cancel,inv_inv,hm] at hh
  exact hh le_rfl

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
