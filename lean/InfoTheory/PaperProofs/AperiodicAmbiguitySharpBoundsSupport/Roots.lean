module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Modes
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Unique principal roots and the endpoint test. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
open Real Set

variable {b α u v : ℝ}

theorem oriented {F : ℝ → ℝ} {a c : ℝ} (hac : a < c) (hc : ContinuousOn F (Icc a c))
    (hl : F a < 0) (hr : 0 < F c)
    (huniq : ∀ x ∈ Ioo a c, ∀ y ∈ Ioo a c, F x = 0 → F y = 0 → x = y) :
    ∃ u ∈ Ioo a c, F u = 0 ∧
      ∀ x ∈ Ioo a c, (F x < 0 ↔ x < u) ∧ (0 < F x ↔ u < x) := by
  have root {x y : ℝ} (hx : a ≤ x) (hy : y ≤ c) (hxy : x < y)
      (hx' : F x < 0) (hy' : 0 < F y) :
      ∃ u ∈ Ioo x y, F u = 0 := by
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc hxy.le (hc.mono (Icc_subset_Icc hx hy))
      (show (0:ℝ) ∈ Icc (F x) (F y) from ⟨hx'.le,hy'.le⟩)
    exact ⟨u,⟨lt_of_le_of_ne hu.1 (by rintro rfl;linarith),
      lt_of_le_of_ne hu.2 (by rintro rfl;linarith)⟩,he⟩
  obtain ⟨u,hu,he⟩ := root le_rfl le_rfl hac hl hr
  refine ⟨u,hu,he,fun x hx => ?_⟩
  rcases lt_trichotomy (F x) 0 with hn|hn|hn
  · obtain ⟨y,hy,hy'⟩ := root hx.1.le le_rfl hx.2 hn hr
    have h := huniq y ⟨hx.1.trans hy.1,hy.2⟩ u hu hy' he
    exact ⟨iff_of_true hn (by linarith [hy.1]),iff_of_false (not_lt.mpr hn.le) (by linarith [hy.1])⟩
  · rw [huniq x hx u hu hn he,he];simp
  obtain ⟨y,hy,hy'⟩ := root le_rfl hx.2.le hx.1 hl hn
  have h := huniq y ⟨hy.1,hy.2.trans hx.2⟩ u hu hy' he
  exact ⟨iff_of_false (not_lt.mpr hn.le) (by linarith [hy.2]),iff_of_true hn (by linarith [hy.2])⟩

theorem value_anti (ha : 0 < α) (hb : 2*α < b) (hu : 0 < u) (hv : 0 < v) :
    value b α v < value b α u ↔ u < v := by
  have hb' : 0 < b := by linarith
  unfold value
  field_simp
  constructor <;> intro h <;> nlinarith

theorem value_inj (ha : 0 < α) (hb : 2*α < b) (hu : 0 < u) (hv : 0 < v)
    (he : value b α u = value b α v) : u = v := by
  exact le_antisymm (le_of_not_gt (fun h => ((value_anti ha hb hv hu).mpr h).ne he))
    (le_of_not_gt (fun h => ((value_anti ha hb hu hv).mpr h).ne he.symm))

def E (b α u : ℝ) := -(b-2*α)^2*cos u + (u^2*coeff b α-4*α*(b-α))*sinc u
def O (b α u : ℝ) := -(b-2*α)*cos u - 2*α*sinc u

theorem E_eq (b α : ℝ) (hu : 0 < u) : E b α u = evenEq b α u := by
  rw [E,evenEq,sinc_of_ne_zero hu.ne']
  field_simp

theorem O_eq (b α : ℝ) (hu : 0 < u) : O b α u = -oddEq b α u/u := by
  rw [O,oddEq,sinc_of_ne_zero hu.ne']
  field_simp
  ring

theorem even_root (ha : 0 < α) (hb : 2*α < b) :
    ∃ u ∈ Ioo 0 π, evenEq b α u = 0 ∧
      ∀ x ∈ Ioo 0 π, (evenEq b α x < 0 ↔ x < u) ∧ (0 < evenEq b α x ↔ u < x) := by
  have hc : Continuous (E b α) := by
    have hs := continuous_sinc
    unfold E; fun_prop
  have hl : E b α 0 < 0 := by
    simp [E]
    nlinarith [mul_pos ha (show 0 < b-α by linarith)]
  have hr : 0 < E b α π := by
    have hd : 0 < b-2*α := by linarith
    simp [E,sinc_of_ne_zero pi_ne_zero]
    positivity
  have hu (x : ℝ) (hx : x ∈ Ioo 0 π) (y : ℝ) (hy : y ∈ Ioo 0 π)
      (he : E b α x = 0) (he' : E b α y = 0) : x = y :=
    value_inj ha hb hx.1 hy.1
      ((leading_even ha hb hx ((E_eq b α hx.1).symm.trans he)).unique
        (leading_even ha hb hy ((E_eq b α hy.1).symm.trans he')))
  obtain ⟨u,h,he,hs⟩ := oriented pi_pos hc.continuousOn hl hr hu
  refine ⟨u,h,(E_eq b α h.1).symm.trans he,fun x hx => ?_⟩
  rw [← E_eq b α hx.1]; exact hs x hx

theorem odd_root (ha : 0 < α) (hb : 2*α < b) :
    ∃ v ∈ Ioo (π/2) π, oddEq b α v = 0 ∧
      ∀ x ∈ Ioo 0 π, (0 < oddEq b α x ↔ x < v) ∧ (oddEq b α x < 0 ↔ v < x) := by
  have hc : Continuous (O b α) := by
    have hs := continuous_sinc
    unfold O; fun_prop
  have hl : O b α 0 < 0 := by simp [O];linarith
  have hr : 0 < O b α π := by simp [O,sinc_of_ne_zero pi_ne_zero];linarith
  have hz (x) (hx : 0 < x) : O b α x = 0 → oddEq b α x = 0 := by
    rw [O_eq b α hx,div_eq_zero_iff]
    simp [hx.ne']
  have hu (x : ℝ) (hx : x ∈ Ioo 0 π) (y : ℝ) (hy : y ∈ Ioo 0 π)
      (he : O b α x = 0) (he' : O b α y = 0) : x = y :=
    value_inj ha hb hx.1 hy.1 ((leading_odd ha hb hx (hz x hx.1 he)).unique
      (leading_odd ha hb hy (hz y hy.1 he')))
  obtain ⟨u,h,he,hs⟩ := oriented pi_pos hc.continuousOn hl hr hu
  have hs' (x) (hx : x ∈ Ioo 0 π) :
      (0 < oddEq b α x ↔ x < u) ∧ (oddEq b α x < 0 ↔ u < x) := by
    obtain ⟨h₁,h₂⟩ := hs x hx
    rw [O_eq b α hx.1,div_lt_iff₀ hx.1] at h₁
    rw [O_eq b α hx.1,lt_div_iff₀ hx.1] at h₂
    simpa using And.intro h₁ h₂
  have hm : π/2 < u := (hs' _ ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).1.mp
    (by simp [oddEq];positivity)
  exact ⟨_,⟨hm,h.2⟩,hz u h.1 he,hs'⟩

theorem endpoint (ha : 0 < α) (hb : 2*α < b) (hu : u ∈ Ioo 0 π)
    (hv : v ∈ Ioo (π/2) π) (ho : oddEq b α v = 0) :
    (0 < evenW b α u (α/2) ↔ u < v) ∧
    (u < v ↔ value b α v < value b α u) := by
  have hv' : 0 < v := by linarith [hv.1,pi_pos]
  obtain ⟨v',hv'',ho',hs⟩ := odd_root ha hb
  have hvp : 0 < v' := by linarith [hv''.1,pi_pos]
  have he : v = v' := value_inj ha hb hv' hvp ((leading_odd ha hb ⟨hv',hv.2⟩ ho).unique
    (leading_odd ha hb ⟨hvp,hv''.2⟩ ho'))
  refine ⟨?_,(value_anti ha hb hu.1 hv').symm⟩
  rw [he,← (hs u hu).1]
  simp only [evenW,wave,offset,phase_end ha,zero_mul,one_mul,add_zero,oddEq]
  have hh : 0 < b-2*α := by linarith
  have h := hu.1
  field_simp
  ring_nf

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds.SL
