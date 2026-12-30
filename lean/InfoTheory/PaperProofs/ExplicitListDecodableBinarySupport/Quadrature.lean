import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Cell

/-! Sharp local error comparison for the square-root density. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary
open Real Set MeasureTheory Filter Topology

lemma affine_area (k l r : ℝ) :
    (∫ x in l..r, k^2*(r-x)) = (k*(r-l))^2/2 := by
  have hi : IntervalIntegrable (fun x => k^2*(r-x)) volume l r :=
    (show Continuous (fun x => k^2*(r-x)) by fun_prop).intervalIntegrable _ _
  have hd (x : ℝ) (_ : x ∈ uIcc l r) :
      HasDerivAt (fun t => -(k*(r-t))^2/2) (k^2*(r-x)) x := by
    convert (((((hasDerivAt_id' x).const_sub r).const_mul k).pow 2).neg.div_const 2) using 1 <;>
      simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

variable {p l r k : ℝ} (hp : p ∈ Ioo (0:ℝ) (1/2)) (h : Cell p l r)
include hp h

lemma Cell.err_min (hl : 0 < l) (hk : 0 ≤ k) (hmin : ∀ t ∈ Icc l r, k ≤ density p t) :
    (k*(r-l))^2/2 ≤ err p l r := by
  rw [← affine_area,h.err_eq hp]
  refine intervalIntegral.integral_mono_on h.ord
    ((show Continuous (fun x => k^2*(r-x)) by fun_prop).intervalIntegrable _ _)
    ((h.f_int hp).sub intervalIntegrable_const) ?_
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · simp [he]
  obtain ⟨t,ht,he'⟩ := h.secant hp hx he
  have hm := pow_le_pow_left₀ hk (hmin t ht) 2
  rw [density,sq_sqrt (weight_pos hp ⟨hl.trans_le ht.1,ht.2.trans h.cap⟩).le] at hm
  rw [he']
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hx.2)

lemma Cell.err_max (hl : 0 < l) (hmax : ∀ t ∈ Icc l r, density p t ≤ k) :
    err p l r ≤ (k*(r-l))^2/2 := by
  rw [← affine_area,h.err_eq hp]
  refine intervalIntegral.integral_mono_on h.ord
    ((h.f_int hp).sub intervalIntegrable_const)
    ((show Continuous (fun x => k^2*(r-x)) by fun_prop).intervalIntegrable _ _) ?_
  intro x hx
  rcases hx.2.eq_or_lt with he|he
  · simp [he]
  obtain ⟨t,ht,he'⟩ := h.secant hp hx he
  have hm := pow_le_pow_left₀ (show 0 ≤ density p t from sqrt_nonneg _) (hmax t ht) 2
  rw [density,sq_sqrt (weight_pos hp ⟨hl.trans_le ht.1,ht.2.trans h.cap⟩).le] at hm
  rw [he']
  exact mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hx.2)

lemma Cell.mass_min (hm : ∀ t ∈ Icc l r, k ≤ density p t) :
    k*(r-l) ≤ mass p r-mass p l := by
  rw [h.mass_eq hp]
  refine le_trans ?_ (intervalIntegral.integral_mono_on h.ord
    (intervalIntegrable_const (c:=k)) (h.d_int hp) hm)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

lemma Cell.mass_max (hm : ∀ t ∈ Icc l r, density p t ≤ k) :
    mass p r-mass p l ≤ k*(r-l) := by
  rw [h.mass_eq hp]
  refine (intervalIntegral.integral_mono_on h.ord (h.d_int hp)
    (intervalIntegrable_const (c:=k)) hm).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

open Lean in
run_cmd do
  for n in #[``affine_area, ``Cell.err_min, ``Cell.err_max, ``Cell.mass_min, ``Cell.mass_max] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary
end
