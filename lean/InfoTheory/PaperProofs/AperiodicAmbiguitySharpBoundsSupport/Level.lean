module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Trial
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Odd

/-! Exact level-set characterization, including rescaled thresholds. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real MeasureTheory Set
variable {α β b c u v : ℝ}

theorem even_end (ha : 0 < α) (hb : 2*α < b) (hu : 0 < u) :
    evenW b α u (α/2) = oddEq b α u/(u*(b-2*α)) := by
  have hd : 0 < b-2*α := by linarith
  simp only [evenW,wave,phase_end ha,zero_mul,one_mul,add_zero,offset,oddEq]
  field_simp

theorem even_floor (ha : 0 < α) (hu : u ∈ Ioo 0 π) (b : ℝ)
    {x : ℝ} (hx : x ∈ Icc 0 α) :
    evenW b α u (α/2) ≤ mirror α (evenW b α u) x := by
  have hu' := hu.1
  have ht : 2*u/α*|x-α/2| ≤ u := by
    conv_rhs => rw [← phase_end ha u]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) (by positivity)
  have hh := strictAntiOn_cos.antitoneOn (show 2*u/α*|x-α/2| ∈ Icc 0 π from
    ⟨by positivity,ht.trans hu.2.le⟩) (Ioo_subset_Icc_self hu) ht
  simpa [mirror,evenW,wave,phase_end ha] using hh

theorem even_positive (ha : 0 < α) (hb : 2*α < b) (hu : u ∈ Ioo 0 π)
    (hs : 0 < oddEq b α u) (x) (hx : x ∈ Icc 0 α) :
    0 < mirror α (evenW b α u) x := by
  apply lt_of_lt_of_le _ (even_floor ha hu b hx)
  rw [even_end ha hb hu.1]
  exact div_pos hs (mul_pos hu.1 (sub_pos.mpr hb))

theorem even_trial (ha : 0 < β) (ha' : α ≤ 1) (h : β ≤ α) (hb : 2*β < b)
    (hu : u ∈ Ioo 0 π) (he : evenEq b β u = 0) (ho : 0 ≤ oddEq b β u) (hc : 0 < c) :
    (c⁻¹ ≤ value b β u → 4-b ≤ variational 2 c α) ∧
    (c⁻¹ < value b β u → 4-b < variational 2 c α) := by
  have hf : Continuous (evenW b β u) := by unfold evenW wave;fun_prop
  refine trial ha' h hc (show Continuous (mirror β (evenW b β u)) by unfold mirror;fun_prop)
    ?_ ?_ (mirror_eigen ha hf (leading_even ha hb hu he).1)
  · intro x hx
    apply le_trans _ (even_floor ha hu b hx)
    rw [even_end ha hb hu.1]
    exact div_nonneg ho (mul_nonneg hu.1.le (sub_pos.mpr hb).le)
  rw [mirror_mass ha hf,evenW,wave_mass ha hu.1]
  have h₁ := sin_pos_of_mem_Ioo hu
  have h₂ := hu.1
  have h₃ := sub_pos.mpr hb
  simp only [offset,zero_mul,zero_div,add_zero]
  positivity

theorem level_iff (ha : 0 < α) (ha' : α ≤ 1) (hb : 2*α < b)
    (hu : u ∈ Ioo 0 π) (he : evenEq b α u = 0) (ho : 0 < oddEq b α u) (hc : 0 < c) :
    (4-b < variational 2 c α ↔ (value b α u)⁻¹ < c) ∧
    (c = (value b α u)⁻¹ → variational 2 c α = 4-b) := by
  obtain ⟨v,hv,ho',hs⟩ := odd_root ha hb
  have hv' : 0 < v := by linarith [hv.1,pi_pos]
  have hle := ((value_anti ha hb hu.1 hv').mpr ((hs u hu).1.mp ho)).le
  have hm := variational_upper ha ha' hc (leading_even ha hb hu he)
    (leading_odd ha hb ⟨hv',hv.2⟩ ho') hle
  have hl := even_trial ha ha' le_rfl hb hu he ho.le hc
  have hp : 0 < value b α u := by
    have h := hu.1
    have hb' : 0 < b := by linarith
    unfold value; positivity
  constructor
  · rw [← inv_lt_inv₀ hc (inv_pos.mpr hp),inv_inv]
    exact ⟨fun h => lt_of_not_ge fun hy => h.not_ge (hm hy), hl.2⟩
  intro h
  have h' : c⁻¹ = value b α u := by rw [h,inv_inv]
  exact le_antisymm (hm h'.ge) (hl.1 h'.le)

theorem spectral_one (ha : 0 < α) (ha' : α ≤ 1) (hu : u ∈ Ioo 0 π) (he : evenEq 3 α u = 0)
    (hv : v ∈ Ioo (π/2) π) (ho : oddEq 3 α v = 0) :
    value 3 α v < 0.3076 * α ∧ 0.3076 * α < α/3 ∧ α/3 ≤ value 3 α u ∧
    0 < oddEq 3 α u ∧ (∀ x ∈ Icc 0 α, 0 < mirror α (evenW 3 α u) x) := by
  have h₁ := odd_bound ha hv ho
  have h₂ : 0.3076*α < α/3 := by linarith
  have h₃ := even_bound ha ha' hu he
  have hb : 2*α < 3 := by linarith
  have hs := endpoint ha hb hu hv ho
  have hp := hs.1.mpr (hs.2.mpr (by linarith))
  rw [even_end ha hb hu.1] at hp
  have h₄ : 0 < oddEq 3 α u := by
    rw [lt_div_iff₀ (mul_pos hu.1 (sub_pos.mpr hb)),zero_mul] at hp
    exact hp
  exact ⟨h₁,h₂,h₃,h₄,even_positive ha hb hu h₄⟩

theorem threshold (ha : 0 < α) (ha' : α ≤ 1) (hu : u ∈ Ioo 0 π) (he : evenEq 3 α u = 0)
    (hc : 0 < c) :
    IsGLB {k : ℝ | 0 < k ∧ 1 < variational 2 (c*k) α} (2*u^2/(3*α^2)/c) := by
  have hb : 2*α < 3 := by linarith
  obtain ⟨v,hv,ho,_⟩ := odd_root ha hb
  have hs := (spectral_one ha ha' hu he hv ho).2.2.2.1
  have hh : 0 < 2*u^2/(3*α^2)/c := by have h := hu.1; positivity
  suffices {k : ℝ | 0 < k ∧ 1 < variational 2 (c*k) α} = Ioi (2*u^2/(3*α^2)/c) by
    rw [this]; exact isGLB_Ioi
  ext k
  simp only [mem_ofPred_eq,mem_Ioi]
  by_cases hk : 0 < k
  · have hi := (level_iff ha ha' hb hu he hs (mul_pos hc hk)).1
    rw [show (4:ℝ)-3=1 by norm_num,value,inv_div] at hi
    rw [and_iff_right hk,hi,div_lt_iff₀ hc,mul_comm k]
  simp [hk,not_lt.mpr (le_of_not_gt hk |>.trans hh.le)]

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
